use risc0_zkvm::{compute_image_id, Executor, ExecutorEnv, ExitCode, ExternalProver, ReceiptClaim};
use std::{env, fs, path::Path};

#[test]
fn check_lean_chain() -> Result<(), Box<dyn std::error::Error>> {
    let guest_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let executor = ExternalProver::new("ipc", env::var("RISC0_SERVER_PATH")?);
    let mut parent = None::<ReceiptClaim>;
    let mut parent_header = [0u8; 64];
    for stage in 0u8..=2 {
        let image = fs::read(guest_dir.join(format!("guest-{stage}.bin")))?;
        let id = compute_image_id(&image)?;
        let claim = fs::read(guest_dir.join(format!("claim-{stage}.bin")))?;
        let proof = fs::read(guest_dir.join(format!("term-{stage}.in")))?;
        let author = [stage + 1; 32];
        let citation = [stage; 32];
        let mut header = author.to_vec();
        header.extend(citation);
        let journal = [header.as_slice(), &claim].concat();

        let mut builder = ExecutorEnv::builder();
        builder.segment_limit_po2(17);
        if let Some(ref p) = parent {
            builder.add_assumption(p.clone());
        }
        let env = builder
            .write_slice(&header)
            .write_slice(&parent_header)
            .write_slice(&proof)
            .build()?;
        let result = executor.execute(env, &image)?;
        println!(
            "Stage {stage} has {} cycles and {} segments at 2^17",
            result.cycles(),
            result.segments.len()
        );
        assert_eq!(result.exit_code, ExitCode::Halted(0));
        assert_eq!(result.journal.bytes, journal);

        // Root uses a known-invalid Lean term. Children alter the assumed author's tag.
        let mut changed_header = parent_header;
        let mut rejected = ExecutorEnv::builder();
        let invalid = if let Some(p) = parent {
            rejected.add_assumption(p);
            changed_header[0] ^= 0x80;
            proof
        } else {
            fs::read(guest_dir.join("../../receipts/lean-risc0-4.19.0/wrongapp.in"))?
        };
        let env = rejected
            .write_slice(&header)
            .write_slice(&changed_header)
            .write_slice(&invalid)
            .build()?;
        match executor.execute(env, &image) {
            Ok(out) => {
                assert_eq!(stage, 0);
                assert_eq!(out.exit_code, ExitCode::Halted(1));
                assert!(out.journal.bytes.is_empty());
            }
            Err(err) => {
                println!("Rejected stage {stage}: {err:#}");
                assert!(
                    stage > 0
                        && format!("{err:#}").contains("no receipt found to resolve assumption")
                );
            }
        }
        parent = Some(ReceiptClaim::ok(id, journal));
        parent_header.copy_from_slice(&header);
    }
    Ok(())
}
