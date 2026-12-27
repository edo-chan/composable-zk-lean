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

// Only the checked build can set these parent image IDs, arities and types.
struct Parent {
    image: [u8; 32],
    header_len: usize,
    conclusion: &'static [u8],
}

const PARENTS: &[Parent] = include!("../../parents.rs");

fn main() {
    const STATEMENT: &[u8] = include_bytes!("../../statement.bin");
    const CONCLUSION: &[u8] = include_bytes!("../../conclusion.bin");

    // Header = issuer commitment followed by one certificate ID per premise.
    // Each arity is fixed by the guest image. Signed records are verified outside
    // the guest against this ordered header and the exact resolved receipts.
    let mut header = [0u8; 32 * (1 + PARENTS.len())];
    env::read_slice(&mut header);
    if header.chunks_exact(32).any(|field| field == [0; 32]) {
        env::exit(3)
    }
    let mut journals = Vec::with_capacity(PARENTS.len());
    for parent in PARENTS {
        let mut journal = vec![0u8; parent.header_len];
        env::read_slice(&mut journal);
        if journal.chunks_exact(32).any(|field| field == [0; 32]) {
            env::exit(4)
        }
        journal.extend_from_slice(parent.conclusion);
        journals.push(journal);
    }
    // The zkVM prepends assumptions. Keep the resolved receipt list in the
    // same order as Lean's binders and the certificate IDs in the journal.
    for (parent, journal) in PARENTS.iter().zip(journals).rev() {
        let Ok(()) = env::verify(parent.image, &journal);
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
    env::commit_slice(&header);
    env::commit_slice(CONCLUSION);
}
