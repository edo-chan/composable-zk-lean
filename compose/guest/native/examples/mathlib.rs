// Native proof and replay. Supply an independently built image ID for a new file.
// Public inputs are the reviewed images and Lean-encoded types in that directory.
use bincode::Options;
use risc0_zkvm::{
    compute_image_id,
    sha::{Digestible, Impl, Sha256},
    Digest, ExecutorEnv, ExternalProver, Prover, ProverOpts, Receipt, ReceiptClaim,
};
use std::{env, fs, io::Write, time::Instant};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
const BASE: Digest =
    risc0_zkvm::digest!("81f07c7c671d45fd5e8245252176148f51b20fbe63e37858a886616ad148d8bc");
const COMPOSED: Digest =
    risc0_zkvm::digest!("598cab23adf5d9b6102e06e0d55ce7266bdbf01dbde17afd412a550775120a1c");
const LOCAL: &[u8] =
    b"Lemma local test, Lean 4.19.0, Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b";

struct Claim {
    image: Digest,
    journal: Vec<u8>,
    dependencies: Vec<Digest>,
}

impl Claim {
    fn check(&self, receipt: &Receipt) -> Result<()> {
        receipt.verify(self.image)?;
        if self.journal != receipt.journal.bytes {
            return Err("unexpected public claim".into());
        }
        // A dependency is identified by the exact parent image and journal.
        // Also require the supplied assumptions to be present in citation order.
        let parents = &receipt.inner.composite()?.assumption_receipts;
        if parents.len() != self.dependencies.len() {
            return Err("wrong number of dependencies".into());
        }
        for (parent, expected) in parents.iter().zip(&self.dependencies) {
            if parent.claim_digest()? != *expected {
                return Err("wrong parent claim".into());
            }
        }
        Ok(())
    }

    fn read(&self, path: &str) -> Result<Receipt> {
        let receipt = bincode::DefaultOptions::new()
            .with_fixint_encoding()
            .with_limit(128 << 20)
            .reject_trailing_bytes()
            .deserialize(&fs::read(path)?)?;
        self.check(&receipt)?;
        Ok(receipt)
    }
}

fn field(buf: &mut Vec<u8>, data: &[u8]) -> Result<()> {
    buf.extend(u32::try_from(data.len())?.to_le_bytes());
    buf.extend(data);
    Ok(())
}

fn header() -> Vec<u8> {
    let mut bytes = Impl::hash_bytes(LOCAL).as_bytes().to_vec();
    bytes.resize(64, 0);
    bytes
}

fn main() -> Result<()> {
    let start = Instant::now();
    let args: Vec<_> = env::args().skip(1).collect();
    let [mode, name, path, rest @ ..] = args.as_slice() else {
        return Err("usage: mathlib prove|verify THEOREM RECEIPT [TRUSTED_IMAGE_ID_FILE]".into());
    };
    if name.is_empty() || name.contains('/') || name.contains("..") {
        return Err("invalid theorem name".into());
    }
    let base = BASE;
    // Never derive the expected ID from the untrusted receipt or a supplied guest.
    let (filename, image, parents): (_, Digest, &[&str]) = match rest {
        [pin] => (
            "guest.bin",
            Digest::try_from(fs::read(pin)?.as_slice())?,
            &[],
        ),
        [] if name == "primeSquare" => ("composed.bin", COMPOSED, &["primePositive", "primeBound"]),
        [] => ("base.bin", base, &[]),
        _ => return Err("expected at most one trusted image pin".into()),
    };
    let statement = fs::read(format!("{name}.type"))?;
    let mut prefix = header();
    prefix[32] = u8::try_from(parents.len())?;
    let mut dependencies = Vec::new();
    let mut premises = Vec::new();
    for (i, parent) in parents.iter().enumerate() {
        let mut journal = header();
        prefix[33 + i] = u8::try_from(journal.len() / 32)?;
        journal.extend(fs::read(format!("{parent}.type"))?);
        let digest = ReceiptClaim::ok(base, journal.clone()).digest();
        dependencies.push(digest);
        prefix.extend(digest.as_bytes());
        premises.push(Claim {
            image: base,
            journal,
            dependencies: vec![],
        });
    }
    let expected = Claim {
        image,
        journal: [prefix.as_slice(), &statement].concat(),
        dependencies,
    };
    if mode == "prove" {
        let guest = fs::read(filename)?;
        if compute_image_id(&guest)? != image {
            return Err("unrecognized guest".into());
        }
        let mut builder = ExecutorEnv::builder();
        let mut payload = Vec::new();
        field(&mut payload, &statement)?;
        // RISC Zero prepends each verified assumption. The guest reads in reverse.
        for (parent, claim) in parents.iter().zip(&premises).rev() {
            let receipt = claim.read(&format!("{parent}.receipt"))?;
            builder.add_assumption(receipt);
            payload.extend(claim.image.as_bytes());
            field(&mut payload, &claim.journal)?;
        }
        payload.extend(fs::read(format!("witness/{name}.term"))?);
        let mut input = prefix;
        field(&mut input, &payload)?;
        let power = env::var("BENCH_PO2")
            .unwrap_or_else(|_| "18".into())
            .parse()?;
        builder
            .segment_limit_po2(power)
            .session_limit(Some(256 << 20))
            .write_slice(&input);
        let prover = ExternalProver::new("ipc", env::var("RISC0_SERVER_PATH")?);
        let info = prover.prove_with_opts(builder.build()?, &guest, &ProverOpts::composite())?;
        println!(
            "Proved {name} in {:.3}s. {:?}",
            start.elapsed().as_secs_f64(),
            info.stats
        );
        expected.check(&info.receipt)?;
        fs::File::create_new(path)?.write_all(&bincode::serialize(&info.receipt)?)?;
    } else if mode != "verify" {
        return Err("expected prove or verify".into());
    }
    let check = Instant::now();
    expected.read(path)?;
    println!(
        "Verified {name}, {} parents, {} bytes in {:.3}s. Total {:.3}s",
        parents.len(),
        fs::metadata(path)?.len(),
        check.elapsed().as_secs_f64(),
        start.elapsed().as_secs_f64()
    );
    Ok(())
}
