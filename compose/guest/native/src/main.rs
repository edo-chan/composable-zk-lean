use bincode::Options;
use risc0_zkvm::{compute_image_id, ExecutorEnv, ExternalProver, Prover, ProverOpts, Receipt};
use std::{env, fs, io::Write};

// Local fixture tool for producing a complete, self-contained assumption tree.
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = env::args().skip(1).collect();
    let (stage, prefix, output, parent) = match args.as_slice() {
        [s, prefix, output] if s == "0" => (0, prefix, output, None),
        [s, prefix, output, parent] if s == "1" || s == "2" => {
            (s.parse::<u8>()?, prefix, output, Some(parent))
        }
        _ => return Err("From guest/ use lean-issue 0|1|2 header.bin out.bin [parent.bin]".into()),
    };
    let header = fs::read(prefix)?;
    let ([current, parent_header], []) = header.as_chunks::<64>() else {
        return Err("expected a 128-byte header".into());
    };
    let guest = fs::read(format!("guest-{stage}.bin"))?;
    let id = compute_image_id(&guest)?;
    if id.to_string() != fs::read_to_string(format!("image-{stage}.txt"))?.trim() {
        return Err("guest does not match the expected image ID".into());
    }
    let claim = fs::read(format!("claim-{stage}.bin"))?;
    let term = fs::read(format!("term-{stage}.in"))?;
    let mut builder = ExecutorEnv::builder();
    builder.write_slice(&header).write_slice(&term);
    if let Ok(po2) = env::var("LEAN_PO2") {
        builder.segment_limit_po2(po2.parse()?);
    }
    if let Some(path) = parent {
        let prev = stage.checked_sub(1).ok_or("root cannot cite a parent")?;
        let receipt: Receipt = bincode::DefaultOptions::new()
            .with_fixint_encoding()
            .with_limit(16 * 1024 * 1024)
            .reject_trailing_bytes()
            .deserialize(&fs::read(path)?)?;
        let parent_guest = fs::read(format!("guest-{prev}.bin"))?;
        receipt.verify(compute_image_id(&parent_guest)?)?;
        let expected = fs::read(format!("claim-{prev}.bin"))?;
        if receipt.journal.bytes != [parent_header.as_slice(), &expected].concat() {
            return Err("the parent header or theorem is incorrect".into());
        }
        builder.add_assumption(receipt);
    }
    let prover = ExternalProver::new("ipc", env::var("RISC0_SERVER_PATH")?);
    let info = prover.prove_with_opts(builder.build()?, &guest, &ProverOpts::composite())?;
    info.receipt.verify(id)?;
    if info.receipt.journal.bytes != [current.as_slice(), &claim].concat() {
        return Err("the signed header or theorem is incorrect".into());
    }
    let bytes = bincode::serialize(&info.receipt)?;
    fs::File::create_new(output)?.write_all(&bytes)?;
    println!(
        "Verified guest {id}, {} bytes, {} cycles",
        bytes.len(),
        info.stats.user_cycles
    );
    Ok(())
}
