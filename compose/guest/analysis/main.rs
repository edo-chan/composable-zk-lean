#![no_main]
risc0_zkvm::guest::entry!(main);
use risc0_zkvm::guest::env;

extern "C" {
    fn probe(
        imports: *const u8,
        ilen: usize,
        claim: *const u8,
        clen: usize,
        proof: *const u8,
        plen: usize,
    ) -> i32;
}

// The Lean runtime's C++ failure callbacks must never yield a success receipt.
#[no_mangle]
pub extern "C" fn stage(_: u32) {}
#[no_mangle]
pub extern "C" fn guest_stop(_: u32) -> ! {
    env::exit(1)
}
#[no_mangle]
pub extern "C" fn guest_output(_: *const u8, _: usize) {}
#[no_mangle]
pub extern "C" fn guest_heap() -> *mut u8 {
    let Ok(layout) = std::alloc::Layout::from_size_align(1 << 23, 16) else {
        env::exit(2)
    };
    // The C++ adapter implements sbrk over an 8 MiB region for this guest run.
    let ptr = unsafe { std::alloc::alloc(layout) };
    if ptr.is_null() {
        env::exit(2)
    }
    ptr
}

fn main() {
    const STATEMENT: &[u8] = include_bytes!("../../statement.bin");
    const CONCLUSION: &[u8] = include_bytes!("../../conclusion.bin");
    const PREMISE: &[u8] = include_bytes!("../../premise.bin");
    const PARENT_IMAGE: [u8; 32] = *include_bytes!("../../parent-id.bin");

    let mut author = [0u8; 32];
    let mut citation = [0u8; 32];
    let mut parent_author = [0u8; 32];
    let mut parent_citation = [0u8; 32];
    env::read_slice(&mut author);
    env::read_slice(&mut citation);
    env::read_slice(&mut parent_author);
    env::read_slice(&mut parent_citation);
    let zero = [0u8; 32];
    if author == zero {
        env::exit(3)
    }
    if PREMISE.is_empty() {
        if citation != zero || parent_author != zero || parent_citation != zero {
            env::exit(4)
        }
    } else {
        if citation == zero || parent_author == zero {
            env::exit(5)
        }
        // The verifier resolves this assumption with the signed parent's receipt.
        let journal = [
            parent_author.as_slice(),
            parent_citation.as_slice(),
            PREMISE,
        ]
        .concat();
        let Ok(()) = env::verify(PARENT_IMAGE, &journal);
    }

    let mut input = [0u8; 4];
    env::read_slice(&mut input);
    let mut buffer = [0u8; 16384];
    let Ok(len @ 1..=16384) = usize::try_from(u32::from_le_bytes(input)) else {
        env::exit(6)
    };
    let Some(proof) = buffer.get_mut(..len) else {
        env::exit(6)
    };
    env::read_slice(proof);
    // Both slices remain live and immutable throughout the synchronous kernel check.
    let imports = include_bytes!("../../imports.bin");
    let accepted = unsafe {
        probe(
            imports.as_ptr(),
            imports.len(),
            STATEMENT.as_ptr(),
            STATEMENT.len(),
            proof.as_ptr(),
            proof.len(),
        )
    };
    if accepted != 1 {
        env::exit(7)
    }
    env::commit_slice(&author);
    env::commit_slice(&citation);
    env::commit_slice(CONCLUSION);
}
