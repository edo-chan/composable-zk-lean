// Independent segment verification follows RISC Zero 3.2 CompositeReceipt.
// Instead of duplicating the same receipt in every branch, the caller verifies
// each parent once, then supplies its pinned image and authenticated journal.
use crate::receipt::buffer;
use bincode::Options;
use risc0_zkvm::{
    sha::Digestible, Assumption, Digest, ExitCode, ReceiptClaim, SegmentReceipt, VerifierContext,
};

const LIMIT: usize = 1024 * 1024;

#[no_mangle]
pub extern "C" fn check_segment(length: usize, index: u32, last: u32, parents: u32) -> u32 {
    if length > LIMIT || last > 1 || parents > 3 {
        return 0;
    }
    // Each synchronous invocation is isolated in a non-shared verifier instance.
    let bytes = unsafe { std::slice::from_raw_parts_mut(buffer(), length) };
    match verify(bytes, index, last == 1, parents) {
        Ok(post) => {
            bytes[..32].copy_from_slice(post.as_bytes());
            1
        }
        Err(()) => 0,
    }
}

fn read_claim(data: &mut &[u8]) -> Result<ReceiptClaim, ()> {
    let image: [u8; 32] = data.split_off(..32).ok_or(())?.try_into().map_err(|_| ())?;
    let size =
        u32::from_le_bytes(data.split_off(..4).ok_or(())?.try_into().map_err(|_| ())?) as usize;
    if !(32..=4096).contains(&size) {
        return Err(());
    }
    let journal = data.split_off(..size).ok_or(())?;
    Ok(ReceiptClaim::ok(Digest::from(image), journal.to_vec()))
}

fn verify(mut data: &[u8], index: u32, last: bool, parents: u32) -> Result<Digest, ()> {
    let expected: [u8; 32] = data.split_off(..32).ok_or(())?.try_into().map_err(|_| ())?;
    let mut target = read_claim(&mut data)?;
    let mut assumptions = Vec::new();
    for _ in 0..parents {
        assumptions.push(Assumption {
            claim: read_claim(&mut data)?.digest(),
            control_root: Digest::ZERO,
        });
    }
    let segment: SegmentReceipt = bincode::DefaultOptions::new()
        .with_fixint_encoding()
        .with_limit(LIMIT as u64)
        .reject_trailing_bytes()
        .deserialize(data)
        .map_err(|_| ())?;
    segment
        .verify_integrity_with_context(&VerifierContext::default())
        .map_err(|_| ())?;
    let mut claim = segment.claim;
    if segment.index != index
        || claim.pre.digest() != Digest::from(expected)
        || (index == 0 && claim.pre.digest() != target.pre.digest())
        || claim.input.digest() != target.input.digest()
    {
        return Err(());
    }
    if !last {
        if claim.exit_code != ExitCode::SystemSplit || !claim.output.is_none() {
            return Err(());
        }
        return Ok(claim.post.as_value().map_err(|_| ())?.digest());
    }
    // All prior transitions were verified against the previous post-state.
    // Compare the full output, including ordered assumptions, before discharge.
    target
        .output
        .as_value_mut()
        .map_err(|_| ())?
        .as_mut()
        .ok_or(())?
        .assumptions = assumptions.into();
    claim.pre = target.pre.clone();
    if claim.digest() != target.digest() {
        return Err(());
    }
    Ok(claim.post.digest())
}
