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

#[no_mangle]
pub unsafe extern "C" fn emit(p: *const u8, n: usize) {
    env::write_slice(std::slice::from_raw_parts(p, n));
}
fn read() -> Vec<u8> {
    let mut size = [0u8; 4];
    env::read_slice(&mut size);
    let mut bytes = vec![0; u32::from_le_bytes(size) as usize];
    env::read_slice(&mut bytes);
    bytes
}
fn main() {
    let imports = read();
    let claim = read();
    unsafe {
        probe(
            imports.as_ptr(),
            imports.len(),
            claim.as_ptr(),
            claim.len(),
            std::ptr::null(),
            0,
        );
    }
}
