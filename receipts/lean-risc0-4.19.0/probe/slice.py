import re,os,sys,pathlib,json,subprocess as sp,concurrent.futures as cf,collections
P=pathlib.Path
source=P('lean4/stage0/stdlib')
pat=re.compile(r'^(?:static|LEAN_EXPORT) [a-zA-Z0-9_*]+ (\w+)\([^\n]*?\) \{\s*$',re.M)
if not P('index.json').exists():
 idx={}
 for path in source.rglob('*.c'):
  if any(x in path.parts for x in ['Elab','Meta','Compiler','Server','Widget','Lake','Parser','PrettyPrinter','Linter','DocString']):continue
  for k in pat.findall(path.read_text()):
   idx[k.removeprefix('_init_')]=str(path.relative_to(source).with_suffix('')).replace('/','.')
 P('index.json').write_text(json.dumps(idx))
idx=json.loads(P('index.json').read_text())
root=set(k for k in P('roots').read_text().splitlines() if k.startswith('lean_') or k=='probe_empty')-{'lean_generated_init'}
refs=re.compile(r'\b(?:l_|lean_)[a-zA-Z0-9_]+\b')
func={};module={};decls=collections.defaultdict(dict);const={};done=set();globals_map={}
def load(p):
 if p in done:return
 done.add(p)
 mod=p.stem
 text=p.read_text()
 marks=list(pat.finditer(text))
 first=text[:marks[0].start()]
 for ln in first.splitlines():
  ex=re.match(r'^(?:extern |static |LEAN_EXPORT )?\w+\*? (\w+)[(;]',ln)
  if ex:decls[mod][ex[1]]=ln
 for i,m in enumerate(marks):
  k=m[1]
  if k.startswith('initialize_'):continue
  t=text[m.start():marks[i+1].start() if i<len(marks)-1 else len(text)]
  t=t.split('\n}\n}\n')[0]+'\n}\n}\n' if '\n}\n}\n' in t and '\n}\n}\n'==t.rstrip()[-4:]+'\n' and False else t
  t=t.split('\nlean_object* initialize_')[0].split('\nstatic bool _G_initialized')[0]
  if k.startswith('_init_'):
   orig=k[6:]
   init=re.search('^'+orig+r' = .*;\n(?:lean_mark_persistent\('+orig+r'\);\n)?',text[text.rfind('static bool _G_initialized'):],re.M)
   const[orig]=k
   globals_map[orig]=init[0] if init else None
  func[k]=t;module[k]=mod
for rnd in range(15):
 for p in P('gen').glob('*.c'):load(p)
 missing=set();used=set();order=[];inc=collections.defaultdict(set)
 def add(k):
  if k in used:return
  used.add(k)
  if k in const:
   add(const[k]); order.append(k)
  elif k in func:
   for ref in refs.findall(func[k]):
    inc[module[k]].add(ref);add(ref)
  else:missing.add(k)
 for k in sorted(root):add(k)
 new={idx[k] for k in missing if k in idx and not P('gen/'+idx[k]+'.c').exists()}
 print('Round',rnd,'functions',len(used),'constants',len(order),'generating',len(new),sorted(new)[:8],flush=True)
 if not new:break
 with cf.ThreadPoolExecutor(max_workers=5) as pool:
  list(pool.map(lambda x:sp.run(['./module',x],check=True),sorted(new)))
print('Missing',sorted(k for k in missing if k.startswith('l_'))[:15], 'missing root',root&missing)
print('Extra init', [k for k in order if not globals_map[k]][:8])
out=['#include <lean/lean.h>']
dnames=set()
for k in sorted(used):
 if k in const:
  out.append(decls[module[const[k]]][k])
  dnames.add(k)
 elif k in func:
  out.append(func[k].split(' {')[0]+';');dnames.add(k)
for m,ss in inc.items():
 for k in sorted(ss):
  if k not in dnames and k in decls[m]:
   out.append(decls[m][k]);dnames.add(k)
for k in sorted(used):
 if k in func:out.append(func[k])
out+=['void lean_generated_init(void) {']
for k in order:
 if globals_map[k]:out.append(globals_map[k].strip())
out+=['}']
P('slice.c').write_text('\n'.join(out))
