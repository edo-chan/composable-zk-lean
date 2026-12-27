use risc0_zkvm::{compute_image_id, Executor, ExecutorEnv, ExitCode, ExternalProver, ReceiptClaim};
use std::{env, fs, path::Path};

#[test]
fn convergence_and_recurring_error() -> Result<(), Box<dyn std::error::Error>> {
    let guest = Path::new(env!("CARGO_MANIFEST_DIR")).join("../analysis");
    let terms = guest.join("../../site/public/examples/analysis");
    let executor = ExternalProver::new("ipc", env::var("RISC0_SERVER_PATH")?);
    let mut previous = None::<ReceiptClaim>;
    let mut previous_header = [0u8; 64];
    for stage in 0u8..2 {
        let image = fs::read(guest.join(format!("guest-{stage}.bin")))?;
        let id = compute_image_id(&image)?;
        assert_eq!(
            id.to_string(),
            fs::read_to_string(guest.join(format!("image-{stage}.txt")))?.trim()
        );
        let conclusion = fs::read(guest.join(format!("claim-{stage}.bin")))?;
        let term = fs::read(terms.join(format!("term-{stage}.in")))?;
        let header = [[stage + 1; 32], [stage; 32]].concat();
        let journal = [header.as_slice(), &conclusion].concat();
        let mut input = ExecutorEnv::builder();
        input
            .segment_limit_po2(18)
            .session_limit(Some(32 * 1024 * 1024));
        if let Some(ref claim) = previous {
            input.add_assumption(claim.clone());
        }
        let result = executor.execute(
            input
                .write_slice(&header)
                .write_slice(&previous_header)
                .write_slice(&term)
                .build()?,
            &image,
        )?;
        assert_eq!(result.exit_code, ExitCode::Halted(0));
        assert_eq!(result.journal.bytes, journal);
        println!(
            "Stage {stage}: {} cycles, {} segments",
            result.cycles(),
            result.segments.len()
        );

        // A well-formed but ill-typed term must enter the kernel and leave the journal empty.
        let mut wrong = ExecutorEnv::builder();
        if let Some(ref claim) = previous {
            wrong.add_assumption(claim.clone());
        }
        let invalid = fs::read(terms.join(format!("term-{}.in", 1 - stage)))?;
        let rejected = executor.execute(
            wrong
                .write_slice(&header)
                .write_slice(&previous_header)
                .write_slice(&invalid)
                .build()?,
            &image,
        )?;
        assert_eq!(rejected.exit_code, ExitCode::Halted(1));
        assert!(rejected.journal.bytes.is_empty());
        if let Some(claim) = previous {
            for changed in [false, true] {
                let mut bad = ExecutorEnv::builder();
                if changed {
                    bad.add_assumption(claim.clone());
                    previous_header[0] ^= 1;
                }
                let result = executor.execute(
                    bad.write_slice(&header)
                        .write_slice(&previous_header)
                        .write_slice(&term)
                        .build()?,
                    &image,
                );
                let Err(e) = result else {
                    panic!("unresolved premise accepted")
                };
                assert!(
                    format!("{e:#}").contains("no receipt found to resolve assumption"),
                    "{e:#}"
                );
            }
        }
        previous = Some(ReceiptClaim::ok(id, journal));
        previous_header.copy_from_slice(&header);
    }
    Ok(())
}
