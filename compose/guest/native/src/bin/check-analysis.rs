// Execute a conditional theorem in the scratch guest built by check-terms.sh.
// No development receipt is ever generated or accepted here.
use risc0_zkvm::{Executor, ExecutorEnv, ExitCode, ExternalProver};
use std::{env, fs};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let executor = ExternalProver::new("ipc", env::var("RISC0_SERVER_PATH")?);
    let image = fs::read("guest.bin")?;
    let ty = fs::read("statement.bin")?;
    let term = fs::read(env::args_os().nth(1).ok_or("expected proof term path")?)?;
    let size = u32::try_from(term.len())?.to_le_bytes();
    let mut header = [0u8; 128];
    header[0] = 1;
    let input = ExecutorEnv::builder()
        .write_slice(&header)
        .write_slice(&size)
        .write_slice(&term)
        .build()?;
    let execution = executor.execute(input, &image)?;
    if execution.exit_code != ExitCode::Halted(0)
        || execution.journal.bytes != [&header[..64], &ty].concat()
    {
        return Err(format!("Unexpected exit or journal: {:?}", execution.exit_code).into());
    }
    println!("{} cycles", execution.cycles());
    Ok(())
}
