// RISC0_SERVER_PATH=/path/to/r0vm cargo run --locked --example analysis_graph -- OUTPUT
// Execute the images built by analysis/graph/build.py. Never issue, sign or prove.
// ReceiptClaim assumptions exercise guest logic without claiming they are proofs.
use risc0_zkvm::{
    compute_image_id, sha::Digestible, Assumption, Digest, Executor, ExecutorEnv, ExitCode,
    ExternalProver, ReceiptClaim,
};
use std::{collections::BTreeMap, env, fs, path::PathBuf};

struct Executed {
    header: Vec<u8>,
    claim: ReceiptClaim,
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let out = PathBuf::from(
        env::args_os()
            .nth(1)
            .ok_or("expected graph output directory")?,
    );
    let executor = ExternalProver::new("ipc", env::var("RISC0_SERVER_PATH")?);

    if out.as_os_str() == "--snapshot" {
        // Only the two public build inputs are read by the loader. Never take
        // a memory dump of an execution that handled a private witness.
        let image = fs::read("loader.bin")?;
        let mut builder = ExecutorEnv::builder();
        for file in ["imports.bin", "statement.bin"] {
            let data = fs::read(file)?;
            builder
                .write_slice(&u32::try_from(data.len())?.to_le_bytes())
                .write_slice(&data);
        }
        let session = executor.execute(
            builder.stdout(fs::File::create("init.dump")?).build()?,
            &image,
        )?;
        if session.exit_code != ExitCode::Halted(0) || !session.journal.bytes.is_empty() {
            return Err("could not prepare public Lean environment".into());
        }
        return Ok(());
    }
    let mut nodes = BTreeMap::<u8, Executed>::new();
    let mut edges = 0;
    let mut total = 0;
    for line in fs::read_to_string(out.join("graph.tsv"))?.lines() {
        let mut fields = line.split('\t');
        let number = fields.next().ok_or("expected index")?.parse::<u8>()?;
        let name = fields.next().ok_or("expected theorem name")?;
        let ids = fields
            .map(str::parse::<u8>)
            .collect::<Result<Vec<_>, _>>()?;
        let parents = ids
            .iter()
            .map(|id| nodes.get(id).ok_or("missing predecessor"))
            .collect::<Result<Vec<_>, _>>()?;
        let image = fs::read(out.join(format!("guest-{number}.bin")))?;
        let id = compute_image_id(&image)?;
        assert_eq!(
            id.to_string(),
            fs::read_to_string(out.join(format!("image-{number}.txt")))?.trim()
        );
        let conclusion = fs::read(out.join(format!("claim-{number}.bin")))?;
        let witness = fs::read(out.join(format!("term-{number}.in")))?;

        // Stable test IDs uniquely identify the same upstream node on both
        // branches. Actual issuance uses the IDs of signed parent certificates.
        let mut header = [number.checked_add(1).ok_or("bad issuer")?; 32].to_vec();
        for parent in &parents {
            header.extend_from_slice(parent.claim.digest().as_bytes());
        }
        let mut input = header.clone();
        let mut builder = ExecutorEnv::builder();
        let mut assumptions = Vec::new();
        for parent in &parents {
            input.extend_from_slice(&parent.header);
            builder.add_assumption(parent.claim.clone());
            assumptions.push(Assumption {
                claim: parent.claim.digest(),
                control_root: Digest::ZERO,
            });
        }
        // A well-formed Lean.Expr/1 containing Sort 0 decodes successfully,
        // but has type Sort 1. No theorem in the graph has that type.
        let mut wrong_term = input.clone();
        let prop = b"Lean.Expr/1\x01\x00";
        wrong_term.extend_from_slice(&u32::try_from(prop.len())?.to_le_bytes());
        wrong_term.extend_from_slice(prop);
        input.extend_from_slice(&witness);
        let result = executor.execute(builder.write_slice(&input).build()?, &image)?;
        let journal = [header.as_slice(), &conclusion].concat();
        assert_eq!(result.exit_code, ExitCode::Halted(0), "{name}");
        assert_eq!(result.journal.bytes, journal, "{name}");
        let claim = ReceiptClaim::ok(id, journal);
        let mut conditional = claim.clone();
        conditional
            .output
            .as_value_mut()?
            .as_mut()
            .ok_or("missing output")?
            .assumptions = assumptions.into();
        assert_eq!(
            result
                .receipt_claim
                .as_ref()
                .ok_or("missing claim")?
                .digest(),
            conditional.digest(),
            "incorrect assumptions or order in {name}"
        );
        // Resolve the checked claim in binder order, retaining shared ancestors
        // for reuse by sibling nodes. This exercises claim semantics only.
        for (i, parent) in parents.iter().enumerate() {
            if let Some(next) = parents.get(i + 1) {
                assert!(
                    conditional.resolve(&next.claim).is_err(),
                    "out-of-order {name}"
                );
            }
            conditional = conditional.resolve(&parent.claim)?;
        }
        assert_eq!(conditional.digest(), claim.digest());
        let mut invalid = ExecutorEnv::builder();
        for parent in &parents {
            invalid.add_assumption(parent.claim.clone());
        }
        let rejected = executor.execute(invalid.write_slice(&wrong_term).build()?, &image)?;
        assert_eq!(
            rejected.exit_code,
            ExitCode::Halted(1),
            "wrong proof of {name}"
        );
        assert!(rejected.journal.bytes.is_empty());
        // Each rejection differs by just one claim. All other parents and the
        // complete proof input must be identical to the successful execution.
        for (bad, parent) in parents.iter().enumerate() {
            let mut wrong_image = parent.claim.clone();
            wrong_image.pre = risc0_zkvm::MaybePruned::Pruned(Digest::ZERO);
            let mut wrong_journal = parent.claim.clone();
            wrong_journal
                .output
                .as_value_mut()?
                .as_mut()
                .ok_or("missing output")?
                .journal
                .as_value_mut()?
                .push(0);
            for replacement in [None, Some(wrong_image), Some(wrong_journal)] {
                let mut invalid = ExecutorEnv::builder();
                for (i, p) in parents.iter().enumerate() {
                    if i != bad {
                        invalid.add_assumption(p.claim.clone());
                    } else if let Some(ref other) = replacement {
                        invalid.add_assumption(other.clone());
                    }
                }
                let Err(err) = executor.execute(invalid.write_slice(&input).build()?, &image)
                else {
                    return Err(format!("{name} accepted invalid premise {bad}").into());
                };
                assert!(
                    format!("{err:#}").contains("no receipt found to resolve assumption"),
                    "{name}: {err:#}"
                );
            }
            edges += 1;
        }
        total += result.cycles();
        println!("{number} {name} {ids:?}: {} cycles", result.cycles());
        assert!(nodes
            .insert(
                number,
                Executed {
                    header,
                    claim: conditional
                }
            )
            .is_none());
    }
    assert_eq!((nodes.len(), edges), (19, 17));
    println!("19 guests, 17 edges, 19 wrong proofs and 51 invalid parent cases rejected, {total} user cycles");
    Ok(())
}
