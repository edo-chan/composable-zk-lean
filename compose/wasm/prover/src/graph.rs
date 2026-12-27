// Graph nodes carry ordered, unresolved assumptions. RISC Zero 3.2's composite
// prover requires nested receipts, so emit verified segment seals individually.
// Only the graph verifier can discharge the assumptions and join a saved prefix.
use bincode::Options;
use risc0_zkvm::{
    get_prover_server, sha::Digestible, Digest, ExecutorEnv, ExecutorImpl, ExitCode,
    NullSegmentRef, ProverOpts, ReceiptClaim, Segment, VerifierContext,
};
use std::fs;

pub fn prove(arity: u8) -> Result<(), &'static str> {
    if arity > 3 {
        return Err("input");
    }
    let guest = fs::read("/guest").map_err(|_| "image")?;
    let header = fs::read("/header").map_err(|_| "input")?;
    let term = fs::read("/term").map_err(|_| "input")?;
    let skip = fs::read("/skip").map_err(|_| "input")?;
    let skip = u32::from_le_bytes(skip.try_into().map_err(|_| "input")?);
    let (size, body) = term.split_first_chunk::<4>().ok_or("input")?;
    let fields = 1 + usize::from(arity);
    let own = header.get(..32 * fields).ok_or("input")?;
    if !(1..=16384).contains(&body.len())
        || usize::try_from(u32::from_le_bytes(*size)) != Ok(body.len())
        || !header.len().is_multiple_of(32)
        || header.len() > 512
        || guest.len() > 8 << 20
    {
        return Err("input");
    }
    let mut parents = Vec::new();
    for i in 0..arity {
        let raw = fs::read(format!("/image-{i}")).map_err(|_| "parent")?;
        let image = Digest::from_bytes(raw.try_into().map_err(|_| "parent")?);
        let journal = fs::read(format!("/journal-{i}")).map_err(|_| "parent")?;
        parents.push(ReceiptClaim::ok(image, journal));
    }
    let executor = || {
        let mut builder = ExecutorEnv::builder();
        builder
            .segment_limit_po2(18)
            .session_limit(Some(256 << 20))
            .write_slice(&header)
            .write_slice(&term);
        for claim in &parents {
            builder.add_assumption(claim.clone());
        }
        let env = builder.build().map_err(|_| "environment")?;
        ExecutorImpl::from_elf(env, &guest).map_err(|_| "image")
    };

    let checkpoint = std::path::Path::new("/checkpoint").exists();
    if skip > 0 && !checkpoint {
        return Err("resume");
    }
    println!("KERNEL");
    let preview = executor()?
        .run_with_callback(|segment| {
            if checkpoint && skip == 0 {
                fs::write("/trace", bincode::serialize(&segment)?)?;
                println!("SAVE {}", segment.index);
            }
            Ok(Box::new(NullSegmentRef))
        })
        .map_err(|_| "kernel")?;

    if preview.exit_code != ExitCode::Halted(0)
        || !preview
            .journal
            .as_ref()
            .is_some_and(|j| j.bytes.starts_with(own))
    {
        return Err("kernel");
    }
    if preview.assumptions.len() != parents.len()
        || preview
            .assumptions
            .iter()
            .zip(&parents)
            .any(|((a, _), p)| a.control_root != Digest::ZERO || a.claim != p.digest())
    {
        return Err("parent");
    }
    let total = u32::try_from(preview.segments.len()).map_err(|_| "prover")?;
    if skip >= total {
        return Err("resume");
    }
    println!("SEGMENTS {total}");
    let emit = |segment: &Segment| {
        let prover = get_prover_server(&ProverOpts::composite()).map_err(|_| "prover")?;
        let ctx = VerifierContext::default();
        let receipt = prover.prove_segment(&ctx, segment).map_err(|_| "prover")?;
        fs::write(
            "/segment",
            bincode::serialize(&receipt).map_err(|_| "receipt")?,
        )
        .map_err(|_| "receipt")?;
        println!("SEGMENT {}", segment.index);
        Ok::<_, &'static str>(())
    };
    if !checkpoint {
        let proven = executor()?
            .run_with_callback(|segment| {
                emit(&segment).map_err(std::io::Error::other)?;
                Ok(Box::new(NullSegmentRef))
            })
            .map_err(|_| "prover")?;
        if preview.segments.len() != proven.segments.len()
            || preview.claim().map_err(|_| "verification")?.digest()
                != proven.claim().map_err(|_| "verification")?.digest()
        {
            return Err("verification");
        }
    } else {
        for index in skip..total {
            println!("LOAD {index}");
            let bytes = fs::read("/trace").map_err(|_| "resume")?;
            let segment: Segment = bincode::DefaultOptions::new()
                .with_fixint_encoding()
                .with_limit(16 << 20)
                .reject_trailing_bytes()
                .deserialize(&bytes)
                .map_err(|_| "resume")?;
            if segment.index != index || segment.po2() > 18 {
                return Err("resume");
            }
            emit(&segment)?;
        }
    }
    println!("STREAMED");
    Ok(())
}
