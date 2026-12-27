mod graph;

use bincode::Options;
use risc0_zkvm::{
    compute_image_id, get_prover_server, ExecutorEnv, ExecutorImpl, ExitCode, InnerReceipt,
    ProverOpts, Receipt, Segment, SessionEvents, VerifierContext,
};
use std::fs;

// Select one chain before resolving its guest and its only permitted predecessor.
const TRACKS: [&[(&[u8], &[u8])]; 3] = [
    &[
        (
            include_bytes!("../guest-0.bin"),
            include_bytes!("../claim-0.bin"),
        ),
        (
            include_bytes!("../guest-1.bin"),
            include_bytes!("../claim-1.bin"),
        ),
        (
            include_bytes!("../guest-2.bin"),
            include_bytes!("../claim-2.bin"),
        ),
    ],
    &[
        (
            include_bytes!("../foundations/guest-0.bin"),
            include_bytes!("../foundations/claim-0.bin"),
        ),
        (
            include_bytes!("../foundations/guest-1.bin"),
            include_bytes!("../foundations/claim-1.bin"),
        ),
        (
            include_bytes!("../foundations/guest-2.bin"),
            include_bytes!("../foundations/claim-2.bin"),
        ),
    ],
    &[
        (
            include_bytes!("../analysis/guest-0.bin"),
            include_bytes!("../analysis/claim-0.bin"),
        ),
        (
            include_bytes!("../analysis/guest-1.bin"),
            include_bytes!("../analysis/claim-1.bin"),
        ),
    ],
];

struct Progress;
impl SessionEvents for Progress {
    fn on_post_prove_segment(&self, segment: &Segment) {
        println!("PROVED {}", segment.index + 1);
    }
}

fn main() {
    // Only public status codes cross the worker boundary.
    if let Err(step) = prove() {
        println!("FAILED {step}");
    }
}

fn prove() -> Result<(), &'static str> {
    // Only the worker can select the larger preallocated Emscripten pool.
    let threads = match std::env::args().nth(1).as_deref() {
        Some("16") => "16",
        _ => "8",
    };
    std::env::set_var("RAYON_NUM_THREADS", threads);
    let selection = fs::read("/stage").map_err(|_| "input")?;
    let [track, stage] = selection.as_slice() else {
        return Err("input");
    };
    if *track == 3 {
        return graph::prove(*stage);
    }
    let programs = TRACKS.get(usize::from(*track)).ok_or("input")?;
    let index = usize::from(*stage);
    let &(guest, claim) = programs.get(index).ok_or("input")?;
    let id = compute_image_id(guest).map_err(|_| "image")?;
    let input = fs::read("/input").map_err(|_| "input")?;
    let header = input.get(..64).ok_or("input")?;
    let parent_header = input.get(64..128).ok_or("input")?;
    let (term_limit, parent_limit, segment_po2, session_limit) = match track {
        2 => (16_384, 64 << 20, 18, 32 << 20),
        _ => (1_024, 16 << 20, 17, 8 << 20),
    };
    let term = input.get(128..).ok_or("input")?;
    let (prefix, body) = term.split_first_chunk::<4>().ok_or("input")?;
    if body.is_empty()
        || body.len() > term_limit
        || usize::try_from(u32::from_le_bytes(*prefix)) != Ok(body.len())
    {
        return Err("input");
    }
    let mut builder = ExecutorEnv::builder();
    builder
        .segment_limit_po2(segment_po2)
        .session_limit(Some(session_limit))
        .write_slice(&input);
    if let Some(previous) = index.checked_sub(1) {
        println!("PARENT");
        let &(parent_guest, parent_claim) = programs.get(previous).ok_or("input")?;
        if fs::metadata("/parent").map_err(|_| "parent")?.len() > parent_limit {
            return Err("parent");
        }
        let bytes = fs::read("/parent").map_err(|_| "parent")?;
        let parent: Receipt = bincode::DefaultOptions::new()
            .with_fixint_encoding()
            .with_limit(parent_limit)
            .reject_trailing_bytes()
            .deserialize(&bytes)
            .map_err(|_| "parent")?;
        parent
            .verify(compute_image_id(parent_guest).map_err(|_| "image")?)
            .map_err(|_| "parent")?;
        if parent.journal.bytes != [parent_header, parent_claim].concat() {
            return Err("parent");
        }
        builder.add_assumption(parent);
    }
    println!("KERNEL");
    let env = builder.build().map_err(|_| "environment")?;
    let mut executor = ExecutorImpl::from_elf(env, guest).map_err(|_| "image")?;
    let mut session = executor.run().map_err(|_| "kernel")?;
    drop(executor);
    let expected = [header, claim].concat();
    if session.exit_code != ExitCode::Halted(0)
        || session.journal.as_ref().map(|j| &j.bytes) != Some(&expected)
        || session.assumptions.len() != usize::from(index > 0)
    {
        return Err("kernel");
    }
    session.add_hook(Progress);
    println!("SEGMENTS {}", session.segments.len());

    let prover = get_prover_server(&ProverOpts::composite()).map_err(|_| "prover")?;
    let proof = prover
        .prove_session(&VerifierContext::default(), &session)
        .map_err(|_| "prover")?;
    println!("VERIFYING");
    let InnerReceipt::Composite(ref composite) = proof.receipt.inner else {
        return Err("verification");
    };
    if composite.segments.len() != session.segments.len()
        || composite.assumption_receipts.len() != usize::from(index > 0)
        || proof.receipt.journal.bytes != expected
    {
        return Err("verification");
    }
    drop(session);
    proof.receipt.verify(id).map_err(|_| "verification")?;
    let bytes = bincode::serialize(&proof.receipt).map_err(|_| "receipt")?;
    fs::write("/receipt", bytes).map_err(|_| "receipt")?;
    println!("VERIFIED");
    Ok(())
}
