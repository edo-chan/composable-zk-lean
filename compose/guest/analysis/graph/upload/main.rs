#![no_main]
risc0_zkvm::guest::entry!(main);
use risc0_zkvm::guest::env;

#[repr(C)]
#[derive(Copy, Clone)]
struct Bytes {
    ptr: *const u8,
    len: usize,
}
fn bytes(data: &[u8]) -> Bytes {
    Bytes {
        ptr: data.as_ptr(),
        len: data.len(),
    }
}

extern "C" {
    fn initialize() -> i32;
    fn check_upload(claim: Bytes, proof: Bytes, parents: *const Bytes, count: usize) -> i32;
}

#[no_mangle]
pub extern "C" fn stage(_: u32) {}
#[no_mangle]
pub extern "C" fn guest_stop(_: u32) -> ! {
    env::exit(1)
}
#[no_mangle]
pub extern "C" fn guest_output(_: *const u8, _: usize) {}
#[no_mangle]
pub unsafe extern "C" fn emit(p: *const u8, n: usize) {
    env::write_slice(std::slice::from_raw_parts(p, n));
}

fn take<'a>(input: &mut &'a [u8], length: usize) -> &'a [u8] {
    let Some((value, rest)) = input.split_at_checked(length) else {
        env::exit(6)
    };
    *input = rest;
    value
}

fn field<'a>(input: &mut &'a [u8]) -> &'a [u8] {
    let len = u32::from_le_bytes(take(input, 4).try_into().unwrap()) as usize;
    take(input, len)
}

fn main() {
    if unsafe { initialize() } != 0 {
        return;
    }
    // Issuer, framing (citation count and parent header widths), ordered IDs.
    // The verifier reconstructs this exact header from the verified records.
    let mut header = [0u8; 160];
    env::read_slice(&mut header[..64]);
    let n = header[32] as usize;
    if n > 3 || header[33 + n..64].iter().any(|&x| x != 0) {
        env::exit(3)
    }
    let header = &mut header[..64 + 32 * n];
    if n != 0 {
        env::read_slice(&mut header[64..]);
    }
    let mut word = [0u8; 4];
    env::read_slice(&mut word);
    let mut storage = [0u8; 16384];
    let Some(buf) = storage.get_mut(..u32::from_le_bytes(word) as usize) else {
        env::exit(6)
    };
    env::read_slice(buf);
    let mut input: &[u8] = buf;
    let claim = field(&mut input);
    if claim.len() > 2048 {
        env::exit(6)
    }
    let mut parents = [bytes(&[]); 3];
    // RISC Zero prepends assumptions. No parent type is accepted independently
    // of its journal. The graph verifier pins each image, journal and split.
    for i in (0..n).rev() {
        let image: [u8; 32] = take(&mut input, 32).try_into().unwrap();
        let journal = field(&mut input);
        let width = header[33 + i] as usize;
        if !(1..=5).contains(&width) || journal.len() <= width * 32 {
            env::exit(4)
        }
        let Ok(()) = env::verify(image, journal);
        parents[i] = bytes(&journal[width * 32..]);
    }
    // All pointers borrow the still-live immutable input buffer.
    if unsafe { check_upload(bytes(claim), bytes(input), parents.as_ptr(), n) } != 1 {
        env::exit(7)
    }
    env::commit_slice(header);
    env::commit_slice(claim);
}
