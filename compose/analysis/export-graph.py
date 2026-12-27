"""python3 -B analysis/export-graph.py /path/to/pinned/mathlib

Regenerate the downloadable Lean file only from the reviewed course. Publish
no proof files. Recheck every packaged input in an isolated directory first.
"""
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PUBLIC = HERE.parent / 'site/public'
DEST = PUBLIC / 'examples/graph'
selected_nodes = runpy.run_path(str(HERE.parent / 'guest/analysis/graph/build.py'))['selected_nodes']
mathlib = Path(sys.argv[1]).resolve()
replay = (HERE / 'Replay.lean').read_text()
course = subprocess.check_output(['bash', HERE / 'check-audit.sh']).decode()
if course != (PUBLIC / 'analysis/Sequences.lean').read_text():
    raise ValueError('course differs from reviewed source')


def lean(source, directory, env):
    path = directory / 'Sequences.lean'
    path.write_text(source)
    subprocess.run(['lake', 'env', 'lean', '-DwarningAsError=true', '-DautoImplicit=false',
                    f'--root={directory}', path], check=True, cwd=mathlib, env=env)


# Extract the import names in the same pass that produces the pinned Lean.Env/2.
# Components are plain strings or numeric indices. Reject ambiguous spellings.
names = """
def dotted : Name → String
  | .anonymous => ""
  | .str p s => dotted p ++ "." ++ s
  | .num p i => dotted p ++ "." ++ toString i

def fromDotted (s : String) : Name :=
  (s.splitOn ".").foldl (fun p part =>
    match part.toNat? with
    | some i => Name.num p i
    | none => Name.str p part) .anonymous

"""
capture = """
    let ns := used.map fun c => (dotted c.name).drop 1
    unless ns.map fromDotted == used.map (·.name) do throwError "ambiguous names"
    IO.FS.writeFile (out / s!"{i}.imports") (String.intercalate "\\n" ns.toList)
"""
with TemporaryDirectory() as tmp:
    root = Path(tmp).resolve()
    env = dict(os.environ)
    for key in ('LEAN_REPLAY_OUT', 'LEMMA_OUTPUT', 'LEMMA_STAGE'):
        env.pop(key, None)
    local = HERE.parent.parent / '.tools/lean/bin'
    if local.is_dir():
        env['PATH'] = str(local) + os.pathsep + env['PATH']
    instrumented = replay.replace('def slice ', names + 'def slice ').replace(
        '    for c in used do', capture + '    for c in used do')
    lean(course + (HERE / 'Consequences.lean').read_text() + instrumented,
         root, dict(env, LEAN_REPLAY_OUT=str(root)))
    nodes = selected_nodes(root)
    stages = []
    for i, node in nodes.items():
        parents = ', '.join('`RealAnalysisI.' + nodes[p]['name'] for p in node['parents'])
        imports = json.dumps((root / f'{i}.imports').read_text(), ensure_ascii=False)
        stages.append(f'  ({i}, `RealAnalysisI.{node["name"]}, #[{parents}], '
                      f'"{node["check"].hex()}", {imports})')
    source = course + '\nnamespace CourseReplay' + replay.split('namespace CourseReplay', 1)[1].split('def slice ')[0]
    source = source.split('def writeExpr')[0] + 'def abstractParents' + source.split('def abstractParents')[1]
    source += 'def fromDotted' + names.split('def fromDotted')[1]
    usage, code = (HERE / 'ExportGraph.lean').read_text().split('def stages :', 1)
    source = usage + source + 'def stages :' + code.replace('-- STAGES', ',\n'.join(stages))
    defs = []
    for name in ['ConvergesTo', 'CauchySequence']:
        ty, body = ((root / f'{name}.{k}').read_bytes().hex() for k in ['type', 'term'])
        defs.append(f'    (`RealAnalysisI.{name}, "{ty}", "{body}")')
    source = source.replace('-- DEFINITIONS', ',\n'.join(defs))
    output = root / 'private'
    lean(source, root, dict(env, LEMMA_OUTPUT=str(output)))
    for i in nodes:
        path = f'term-{i}.in'
        if (output / path).read_bytes() != (DEST / path).read_bytes():
            raise ValueError(f'export differs from {path}')
    (DEST / 'Sequences.lean').write_text(source)
    print(f'Matched all {len(nodes)} packaged graph inputs.')
