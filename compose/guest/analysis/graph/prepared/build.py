"""Initialize only the C++ section from public data, before reading any proof."""
from pathlib import Path
import re
import shutil
from struct import unpack_from
import subprocess

HERE = Path(__file__).resolve().parent


def configure(statement):
    shutil.copyfile(HERE / 'entry.cpp', 'entry.cpp')
    shutil.copyfile(HERE / 'state.ld', 'lean-state.ld')
    Path('statement.inc').write_text(','.join(map(str, statement)))
    shim = Path('shim.cpp')
    code = shim.read_text()
    if code.count('8388608') != 2:
        raise ValueError('Review the Lean heap size before preparing a guest')
    shim.write_text(code.replace('8388608', '262144'))

    # Keep the ordinary input, ordered parent checks and journal byte-for-byte
    # the same. The prepared guest supplies its own fixed C++ heap.
    guest = Path('guest/src/main.rs')
    code = guest.read_text()
    start = code.index('#[no_mangle]\npub extern "C" fn guest_heap')
    end = code.index('// Only the checked build', start)
    code = code[:start] + """extern "C" {
    fn initialize() -> i32;
}

#[no_mangle]
pub unsafe extern "C" fn emit(p: *const u8, n: usize) {
    env::write_slice(std::slice::from_raw_parts(p, n));
}

""" + code[end:]
    where = code.index('    // Header =')
    if where > code.index('env::read_slice'):
        raise ValueError('Initialization must precede the first guest input')
    guest.write_text(code[:where] + '    if unsafe { initialize() } != 0 { return; }\n' + code[where:])


def capture(*, heap_size=262144):
    shutil.copyfile('guest.bin', 'loader.bin')
    # The helper runs the loader and checks Halted(0) and an empty journal.
    # Its stdout contains just the linked .lean_state section.
    subprocess.run(['cache/debug/examples/analysis_graph', '--snapshot'], check=True)
    data = Path('init.dump').read_bytes()
    section = re.findall(r'^\s*([0-9a-f]+)\s+[0-9a-f]+\s+([0-9a-f]+)\s+4096 \.lean_state$',
                         Path('guest.map').read_text(), re.M)
    if len(section) != 1:
        raise ValueError('Expected one linked C++ section')
    address, size = (int(x, 16) for x in section[0])
    if not heap_size < size < heap_size + 262144 or size != len(data) or data[:4] != b'NAEL':
        raise ValueError('Invalid public Lean snapshot')

    elf = Path('cache/riscv32im-risc0-zkvm-elf/release/test-kernel')
    buf = bytearray(elf.read_bytes())
    table = unpack_from('<I', buf, 28)[0]
    stride, count = unpack_from('<HH', buf, 42)
    for i in range(count):
        kind, offset, base, _, length, _, flags, _ = unpack_from('<8I', buf, table + stride*i)
        if kind != 1 or flags != 6 or not base <= address <= base + length - size:
            continue
        pos = offset + address - base
        if pos + size > len(buf) or buf[pos:pos+4] != data[:4]:
            raise ValueError('Unexpected C++ section layout')
        buf[pos:pos+size] = data
        elf.write_bytes(buf)
        return subprocess.check_output(['cache/debug/host-kernel'], text=True)
    raise ValueError('Expected a writable section in the linked program')
