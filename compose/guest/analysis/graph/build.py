#!/usr/bin/env python3
"""Build the selected graph with a disposable probe, replay.sh export and new output directory."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
COMPOSE = HERE.parents[2]
# Reviewed graph, premise binder order, conclusions and checked imports from Replay.lean.
# A different graph or kernel environment requires a separate review before changing this pin.
PIN = 'e53b936f8719b65239914cad38688f1244d06f8b8db61ceb8eb7a1779de6e493'


def selected_nodes(export):
    graph = json.loads((export / 'graph.json').read_bytes())
    selected = json.loads((COMPOSE / 'analysis/selection.json').read_bytes())['public']
    nodes = {}
    digest = hashlib.sha256()
    for i, node in enumerate(graph):
        name, parents = node['name'], node['parents']
        if name not in selected:
            continue
        if any(p not in nodes for p in parents):
            raise ValueError(f'{name} has an unavailable or out-of-order parent')
        digest.update(json.dumps([i, name, parents], separators=(',', ':')).encode())
        for suffix in ['check', 'env', 'type']:
            node[suffix] = (export / f'{i}.{suffix}').read_bytes()
            digest.update(hashlib.sha256(node[suffix]).digest())
        nodes[i] = node
    if digest.hexdigest() != PIN or [n['name'] for n in nodes.values()] != selected:
        raise ValueError(f'unreviewed export or selection (digest {digest.hexdigest()})')
    return nodes


def prepare_snapshot(probe, source):
    # The initializer and final guest have separate entry points. Keep all kernel
    # setup and the final private witness decoder identical to the ordinary build.
    prefix, sep, suffix = source.partition('    environment env=Input{imports,ilen}.imports();')
    _, marker, proof = suffix.partition('    expr body = ')
    if not sep or not marker:
        raise ValueError('review changes to the guest entry point first')
    loader, marker, _ = source.partition('    expr body = ')
    Path('entry.cpp').write_text(loader + """
    extern void capture(lean_object*, lean_object*);
    capture(env.raw(), ty.raw());
    return 0;
}
""")
    shim = Path('shim.cpp').read_text()
    Path('shim.cpp').write_text(shim + """
extern "C" void emit(const void*,unsigned);
extern "C" void capture(lean_object* env,lean_object* type) {
    const void *header[3]={base,env,type};
    emit(header,sizeof(header));
    emit(base,top);
}
""")
    shutil.copyfile(HERE / 'freeze.rs', 'guest/src/main.rs')
    compile_entry()
    subprocess.run(['./linkguest'], check=True, stdout=subprocess.DEVNULL)
    shutil.copyfile('guest.bin', 'loader.bin')
    Path('shim.cpp').write_text(shim)
    Path('entry.cpp').write_text('extern "C" void *const frozen[2];\n' + prefix + """
    environment env(static_cast<lean_object *>(frozen[0]), true);
    expr ty(static_cast<lean_object *>(frozen[1]), true);
    expr body = """ + proof)
    shutil.copyfile(HERE / 'main.rs', 'guest/src/main.rs')
    os.environ.update(CARGO_TARGET_DIR=str(probe / 'cache'), RISC0_SERVER_PATH=str(probe / 'rz/r0vm'))
    subprocess.run(['cargo', '+stable', 'build', '--locked', '--offline', '--manifest-path',
                    HERE.parents[1] / 'native/Cargo.toml', '--example', 'analysis_graph'], check=True)


def compile_entry():
    for unit in ['entry', 'shim']:
        obj = Path(f'obj/{unit}.o')
        obj.unlink(missing_ok=True)
        subprocess.run(['./buildone', f'{unit}.cpp'], check=True)
        if not obj.stat().st_size:
            raise ValueError(f'empty object {obj}')


def library_parent_images(nodes, stage):
    """Bind a new leaf to the same parent programs the installed verifier trusts."""
    if stage not in nodes or not nodes[stage]['parents']:
        raise ValueError('Expected a selected theorem with at least one premise')
    root = COMPOSE / 'site/public'
    source = (root / 'graph.js').read_text()
    catalog = json.loads(source.split('export const graph = ', 1)[1])
    images = {}
    for parent in nodes[stage]['parents']:
        spec = catalog[str(parent)]
        node = nodes[parent]
        binary = (root / f'examples/graph/guest-{parent}.bin').read_bytes()
        if (spec['slug'] != node['name'] or spec['parents'] != node['parents']
                or spec['claim'] != node['type'].hex()
                or spec['guestHash'] != hashlib.sha256(binary).hexdigest()
                or not re.fullmatch('[0-9a-f]{64}', spec['image'])):
            raise ValueError(f'Pinned premise differs from checked export at stage {parent}')
        images[parent] = bytes.fromhex(spec['image'])
    return images


def build(probe, export, out, freeze, tune=False, library_leaf=None, expression_cache=False, prepared=False):
    if prepared and (not tune or expression_cache or library_leaf != 5):
        raise ValueError("--prepared requires --snapshot --tune --library-leaf 5 with the stock kernel")
    if expression_cache and not tune:
        raise ValueError("--expression-cache requires --tune")
    if tune and not freeze:
        raise ValueError("--tune requires --snapshot")
    nodes = selected_nodes(export)
    images = {} if library_leaf is None else library_parent_images(nodes, library_leaf)
    if not (probe / 'cache/debug/host-kernel').is_file():
        raise ValueError('expected a disposable rebuilt Lean probe')
    out.mkdir()
    os.environ.update(T=str(probe), CARGO_NET_OFFLINE='true')
    os.chdir(probe)
    for filename in ['entry.cpp', 'decode.h']:
        shutil.copyfile(HERE.parent / filename, filename)
    shutil.copyfile(HERE / 'main.rs', 'guest/src/main.rs')
    shutil.copyfile(COMPOSE.parent / 'receipts/lean-risc0-4.19.0/probe/shim.cpp', 'shim.cpp')
    subprocess.run(['patch', '-s', '-p1'], input=(HERE.parent / 'bool.patch').read_bytes(), check=True)
    Path('obj/snapshot.o').unlink(missing_ok=True)
    if freeze:
        sys.dont_write_bytecode = True
        import snapshot
        prepare_snapshot(probe, Path('entry.cpp').read_text())
    if prepared:
        from prepared.build import configure, capture
        configure(nodes[library_leaf]["check"])
    compile_entry()
    linker = "./linkguest"
    if tune:
        from tuning.install import tune_snapshot
        linker = tune_snapshot(expression_cache, prepared)

    rows = []
    for i, node in nodes.items():
        if library_leaf is not None and library_leaf != i:
            continue
        parents = []
        for p in node['parents']:
            image = images[p]
            size = 32 * (1 + len(nodes[p]['parents']))
            Path(f'parent-{p}.bin').write_bytes(nodes[p]['type'])
            parents.append(f'Parent {{ image: {list(image)}, header_len: {size}, '
                           f'conclusion: include_bytes!("parent-{p}.bin") }}')
        Path('parents.rs').write_text('&[' + ',\n'.join(parents) + ']\n')
        Path('imports.bin').write_bytes(node['env'])
        Path('statement.bin').write_bytes(node['check'])
        Path('conclusion.bin').write_bytes(node['type'])
        if freeze:
            subprocess.run(['cache/debug/examples/analysis_graph', '--snapshot'], check=True)
            relocated = snapshot.assemble(Path('init.dump').read_bytes())
        log = subprocess.check_output([linker], text=True)
        if freeze:
            snapshot.check_link(*relocated)
        if prepared:
            log = capture()
            snapshot.check_link(*relocated)
        match = re.search(r'^Guest ID ([0-9a-f]{64})$', log, re.MULTILINE)
        if not match:
            raise ValueError(f'missing guest ID for {i}')
        images[i] = bytes.fromhex(match[1])
        (out / f'image-{i}.txt').write_text(match[1] + '\n')
        shutil.copyfile('guest.bin', out / f'guest-{i}.bin')
        (out / f'claim-{i}.bin').write_bytes(node['type'])
        term = (export / f'{i}.term').read_bytes()
        (out / f'term-{i}.in').write_bytes(len(term).to_bytes(4, 'little') + term)
        rows.append('\t'.join(map(str, [i, node['name'], *node['parents']])))
        print(rows[-1], flush=True)
    (out / 'graph.tsv').write_text('\n'.join(rows) + '\n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('probe', type=Path)
    parser.add_argument('export', type=Path)
    parser.add_argument('out', type=Path)
    parser.add_argument('--snapshot', action='store_true', help='preinitialize public imports and statement in RV32')
    parser.add_argument('--tune', action='store_true', help='use an optimized guest build in a fresh snapshot probe')
    parser.add_argument('--expression-cache', action='store_true',
                        help='also use the experimental Lean traversal cache, changing C++ source')
    parser.add_argument('--prepared', action='store_true', help='precheck public binders for shiftLimit')
    parser.add_argument('--library-leaf', type=int, metavar='STAGE',
                        help='build just this theorem with the existing library parent image IDs')
    args = parser.parse_args()
    build(args.probe.resolve(), args.export.resolve(), args.out.resolve(), args.snapshot, args.tune, args.library_leaf,
          args.expression_cache, args.prepared)
