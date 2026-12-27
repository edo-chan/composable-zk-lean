"""Build one Lean 4.19 kernel image. No user statement or proof is embedded."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from build import COMPOSE, prepare_snapshot, compile_entry
from prepared.build import configure, capture
from tuning.install import tune_snapshot
import snapshot


def cache_types():
    # Only public catalog TYPES are memoized. The VM compares every input
    # byte and the verifier always checks the original parent receipt.
    source = (COMPOSE / 'site/public/graph.js').read_text()
    catalog = json.loads(source.split('export const graph = ', 1)[1])
    rows = []
    for stage, item in catalog.items():
        data = bytes.fromhex(item['claim'])
        assert data.startswith(b'Lean.Expr/1') and len(data) <= 2048
        values = ','.join(map(str, data))
        rows.append(f'static unsigned char const type_{stage}[] = {{{values}}};')
    rows.append('static Bytes const cached[] = {')
    rows.extend(f'    {{type_{n}, sizeof(type_{n})}},' for n in catalog)
    Path('types.inc').write_text('\n'.join(rows + ['};']))


def build(probe, public_env, out):
    # Reuse only the public sequence environment. The loader needs a trivial
    # expression to relocate, but the guest uses only frozen[0] (environment).
    imports = public_env.read_bytes()
    if hashlib.sha256(imports).hexdigest() != '16c576c213169e56d98f7f14caa2f8f65b74aa4135f396ca85ad1bf67c1ae751':
        raise ValueError('Unreviewed upload environment. Use environment.sh on the pinned Mathlib checkout.')
    placeholder = b'Lean.Expr/1\x01\x00'
    out.mkdir()
    os.environ.update(T=str(probe), CARGO_NET_OFFLINE='true')
    os.chdir(probe)
    for name in ['entry.cpp', 'decode.h']:
        shutil.copyfile(HERE.parent.parent / name, name)
    shutil.copyfile(COMPOSE.parent / 'receipts/lean-risc0-4.19.0/probe/shim.cpp', 'shim.cpp')
    subprocess.run(['patch', '-s', '-p1'], input=(HERE.parent.parent / 'bool.patch').read_bytes(), check=True)
    Path('obj/snapshot.o').unlink(missing_ok=True)
    prepare_snapshot(probe, Path('entry.cpp').read_text())
    configure(placeholder)
    shutil.copyfile(HERE / 'entry.cpp', 'entry.cpp')
    shutil.copyfile(HERE / 'main.rs', 'guest/src/main.rs')
    cache_types()
    compile_entry()
    linker = tune_snapshot(False, True)
    Path('imports.bin').write_bytes(imports)
    Path('statement.bin').write_bytes(placeholder)
    subprocess.run(['cache/debug/examples/analysis_graph', '--snapshot'], check=True)
    relocated = snapshot.assemble(Path('init.dump').read_bytes())
    subprocess.run([linker], check=True)
    snapshot.check_link(*relocated)
    log = capture()
    snapshot.check_link(*relocated)
    image = re.search(r'^Guest ID ([0-9a-f]{64})$', log, re.MULTILINE)[1]
    (out / 'image.txt').write_text(image + '\n')
    shutil.copyfile('guest.bin', out / 'upload.bin')
    print(image, hashlib.sha256(Path('guest.bin').read_bytes()).hexdigest())


if __name__ == '__main__':
    build(*(Path(p).resolve() for p in sys.argv[1:]))
