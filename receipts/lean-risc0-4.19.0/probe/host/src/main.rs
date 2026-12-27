use risc0_zkvm::{compute_image_id,Receipt,InnerReceipt};
fn main() {
 let data=std::fs::read("cache/riscv32im-risc0-zkvm-elf/release/test-kernel").unwrap();
 let combined=risc0_binfmt::ProgramBinary::new(&data,risc0_zkos_v1compat::V1COMPAT_ELF).encode();
 let id=compute_image_id(&combined).unwrap();println!("Guest ID {id}");
 let Some(path)=std::env::args().nth(1) else {std::fs::write("guest.bin",combined).unwrap();return;};
 assert_eq!(std::fs::read("guest.bin").unwrap(),combined);
 let bytes=std::fs::read(path).unwrap();
 let rec: Receipt=bincode::deserialize(&bytes).unwrap();
 match &rec.inner {
  InnerReceipt::Composite(c) => println!("Composite, {} segments",c.segments.len()),
  InnerReceipt::Succinct(_)=>println!("Succinct"),_=>panic!("unexpected receipt type")
 }
 rec.verify(id).unwrap();
 let claim=std::fs::read("claim.bin").unwrap();
 assert_eq!(rec.journal.bytes,claim);
 println!("VERIFIED: receipt {} bytes, public output matches {} bytes of independently exported theorem type",bytes.len(),claim.len());
 assert!(rec.verify([0u32;8]).is_err());
 println!("Rejected unrelated guest ID");
}
