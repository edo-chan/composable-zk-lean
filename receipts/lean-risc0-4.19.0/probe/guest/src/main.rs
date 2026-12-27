#![no_main]
risc0_zkvm::guest::entry!(main);
use risc0_zkvm::guest::env;
extern "C" { fn probe(claim:*const u8, clen:usize, proof:*const u8, plen:usize)->i32; }
#[no_mangle] pub extern "C" fn stage(s:u32){env::log(&format!("stage {s}"));}
#[no_mangle] pub extern "C" fn guest_stop(s:u32)->!{panic!("unsupported/failed runtime operation {s}")}
#[no_mangle] pub unsafe extern "C" fn guest_heap()->*mut u8{
  std::alloc::alloc(std::alloc::Layout::from_size_align(1<<23,16).unwrap())
}
#[no_mangle] pub unsafe extern "C" fn guest_output(ptr: *const u8,n:usize){env::log(&String::from_utf8_lossy(core::slice::from_raw_parts(ptr,n)));}
fn main() {
  let claim=include_bytes!("../../claim.bin");
  let mut input=[0u8;4];
  env::read_slice(&mut input);
  let len=u32::from_le_bytes(input) as usize;
  assert!(len>0 && len<=1024);
  let mut proof=[0u8;1024];
  env::read_slice(&mut proof[..len]);
  let ok=unsafe {probe(claim.as_ptr(),claim.len(),proof.as_ptr(),len)};
  assert_eq!(ok,1);
  env::commit_slice(claim.as_slice());
}
