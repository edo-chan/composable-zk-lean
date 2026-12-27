use bincode::Options;
use hex::FromHex;
use risc0_zkvm::{sha::Digestible, Digest, InnerReceipt, Receipt, ReceiptClaim};
use sha2::{Digest as _, Sha256};

const CLAIMS: [(&str, &[u8]); 3] = [
    (
        include_str!("../../guest/image-0.txt"),
        include_bytes!("../../guest/claim-0.bin"),
    ),
    (
        include_str!("../../guest/image-1.txt"),
        include_bytes!("../../guest/claim-1.bin"),
    ),
    (
        include_str!("../../guest/image-2.txt"),
        include_bytes!("../../guest/claim-2.bin"),
    ),
];

const LEIBNIZ: [(&str, &[u8]); 3] = [
    (
        include_str!("../../guest/foundations/image-0.txt"),
        include_bytes!("../../guest/foundations/claim-0.bin"),
    ),
    (
        include_str!("../../guest/foundations/image-1.txt"),
        include_bytes!("../../guest/foundations/claim-1.bin"),
    ),
    (
        include_str!("../../guest/foundations/image-2.txt"),
        include_bytes!("../../guest/foundations/claim-2.bin"),
    ),
];

const SEQUENCES: [(&str, &[u8]); 2] = [
    (
        include_str!("../../guest/analysis/image-0.txt"),
        include_bytes!("../../guest/analysis/claim-0.bin"),
    ),
    (
        include_str!("../../guest/analysis/image-1.txt"),
        include_bytes!("../../guest/analysis/claim-1.bin"),
    ),
];

const MAX: usize = 48 * 1024 * 1024;
// One isolated wasm instance per request. JS copies the public records and receipt here.
static mut BUFFER: [u8; MAX] = [0; MAX];

#[no_mangle]
pub extern "C" fn buffer() -> *mut u8 {
    std::ptr::addr_of_mut!(BUFFER).cast()
}

#[no_mangle]
pub extern "C" fn check(length: usize, selector: usize, extract: usize) -> usize {
    let (claims, count) = match selector {
        1..=3 => (CLAIMS.as_slice(), selector),
        4..=6 => (LEIBNIZ.as_slice(), selector - 3),
        7..=8 => (SEQUENCES.as_slice(), selector - 6),
        _ => return 0,
    };
    if length > MAX || (selector <= 6 && length > 24 * 1024 * 1024) || extract >= count {
        return 0;
    }
    // Only a single synchronous call can access this private, non-shared memory.
    let data = unsafe { std::slice::from_raw_parts_mut(buffer(), length) };
    let Some((headers, bytes)) = data.split_at_mut_checked(count * 96) else {
        return 0;
    };
    let Ok(result) = verify(headers, bytes, extract, claims) else {
        return 0;
    };
    let Some(output) = data.get_mut(..result.len()) else {
        return 0;
    };
    output.copy_from_slice(&result);
    output.len()
}

fn verify(
    headers: &[u8],
    bytes: &[u8],
    extract: usize,
    claims: &[(&str, &[u8])],
) -> Result<Vec<u8>, ()> {
    let receipt: Receipt = bincode::DefaultOptions::new()
        .with_fixint_encoding()
        .with_limit(48 * 1024 * 1024)
        .reject_trailing_bytes()
        .deserialize(bytes)
        .map_err(|_| ())?;
    let mut composite = receipt.inner.composite().map_err(|_| ())?;
    let max_segments = if claims == SEQUENCES { 160 } else { 64 };
    let mut requested = None;
    // Verify the full tree once. For each embedded assumption additionally require
    // the *exact* signed parent receipt, not merely a proof of the same proposition.
    for (index, record) in headers.chunks_exact(96).enumerate().rev() {
        let (header, hash) = record.split_at_checked(64).ok_or(())?;
        let &(id, ty) = claims.get(index).ok_or(())?;
        let image = Digest::from_hex(id.trim()).map_err(|_| ())?;
        let journal = [header, ty].concat();
        if composite.assumption_receipts.len() != usize::from(index != 0)
            || composite.segments.is_empty()
            || composite.segments.len() > max_segments
            || composite.claim().map_err(|_| ())?.digest()
                != ReceiptClaim::ok(image, journal.clone()).digest()
        {
            return Err(());
        }
        let reconstructed = Receipt::new(InnerReceipt::Composite(composite.clone()), journal);
        let encoded = bincode::serialize(&reconstructed).map_err(|_| ())?;
        if Sha256::digest(&encoded)[..] != *hash {
            return Err(());
        }
        if index == extract {
            requested = Some(encoded);
        }
        if index != 0 {
            composite = composite
                .assumption_receipts
                .first()
                .ok_or(())?
                .composite()
                .map_err(|_| ())?;
        }
    }
    let index = headers.chunks_exact(96).len().checked_sub(1).ok_or(())?;
    let (image, _) = claims.get(index).ok_or(())?;
    receipt
        .verify(Digest::from_hex(image.trim()).map_err(|_| ())?)
        .map_err(|_| ())?;
    requested.ok_or(())
}
