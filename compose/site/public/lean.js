import {graph} from './graph.js'
// Browser front end for a deliberately small fragment of Lean 4. The only
// trusted type check is Lean's C++ kernel inside the pinned guest. Never
// evaluate a file as JS, run user macros, or resolve imports over the network.
export const uploadStage = 255
export const uploadGuest = Object.freeze({
  image: 'bdc8083f3f7cfd317af1e8c30f5401a27a6183fdc3f28d5f3847ccf7a1aca0e9',
  guestHash: 'a13760ccdcbb3a81132620bb606565d32701feb61dae6a100f0e153aaee4c971',
})
export const isUpload = e => e?.track === 3 && e.stage === uploadStage
// The sequence environment includes exactly the declarations needed for
// these catalog statements. Other graph images may use different imports.
const catalog = new Map(Object.entries(graph).map(([n,g])=>[Number(n),g.slug]))
export const lemmaName = e => isUpload(e) ? e.name : e?.track === 3 ? catalog.get(e.stage) : undefined
const known = new Map([['Prop','Prop'], ['Type','Type'], ['Nat','Nat'], ['ℕ','Nat'],
  ['Real','Real'], ['ℝ','Real'], ['RealAnalysisI.ConvergesTo','RealAnalysisI.ConvergesTo'],
  ['ConvergesTo','RealAnalysisI.ConvergesTo'], ['CauchySequence','RealAnalysisI.CauchySequence'],
  ['RealAnalysisI.CauchySequence','RealAnalysisI.CauchySequence'],
  ...['True','True.intro','False','Not','And','And.intro','And.left','And.right','Or','Or.inl','Or.inr',
    'Iff','Iff.intro','Iff.mp','Iff.mpr','Nat.succ','Nat.zero','rfl'].map(x=>[x,x])])
const reserved = new Set(('Eq add theorem lemma axiom def unsafe opaque inductive private example by intro exact '+
  'sorry admit fun forall let in have show from match with if then else do end where import namespace '+
  'variable section open apply assumption return true false class structure instance').split(' '))
const identifier = /^[\p{L}_][\p{L}\p{N}_']{0,63}$/u
const valid = x => typeof x === 'string' && identifier.test(x) && x !== '_' && !reserved.has(x) && !known.has(x)
const utf8 = new TextEncoder()
const ref = name => ({kind:'ref',name})
const app = (fn,...args) => args.reduce((f,arg)=>({kind:'app',fn:f,arg}),fn)
const binary = new Map([['↔',[1,'Iff']],['∨',[2,'Or']],['∧',[3,'And']],['=',[4,'Eq']],['+',[5,'add']]])
const pi = (name, domain, body, implicit=false) => ({kind:'pi', name, domain, body, implicit})
const lam = (name, domain, body, implicit=false) => ({kind:'lam', name, domain, body, implicit})
const wrap = (make, params, body) => params.reduceRight((e,p)=>make(p.name,p.domain,e,p.implicit),body)

function lex(source) {
  if (typeof source !== 'string' || source.length > 65536) throw Error('Choose a Lean file up to 64 KiB.')
  const tokens = []
  const pattern = /\s+|--[^\n]*|\/-|-\/|:=|=>|->|[(){}:,;→∀λ@]|[\p{L}_][\p{N}\p{L}_']*(?:\.[\p{L}_][\p{N}\p{L}_']*)*|./gu
  let depth = 0
  for (const match of source.matchAll(pattern)) {
    const text = match[0]
    if (text === '/-') { depth++; continue }
    if (depth) { if (text === '-/') depth--; continue }
    if (/^\s|^--/.test(text)) continue
    tokens.push(text)
    if (tokens.length > 1024) throw Error('Split the file into smaller theorems.')
  }
  if (depth) throw Error('Unclosed Lean comment.')
  return tokens
}

function parse(source, statementOnly = false) {
  const words = lex(source)
  let pos = 0
  const peek = () => words[pos]
  const eat = x => peek() === x && (++pos > 0)
  function need(x) { if (!eat(x)) throw Error('Expected “'+x+'” near '+(peek()??'the end of the file')+'.') }
  function id(anonymous=false) {
    if (!valid(peek()) && !(anonymous && peek()==='_')) throw Error('Expected a Lean name near '+(peek()??'the end of the file')+'.')
    return words[pos++]
  }
  function group(bare=false) {
    const implicit = !bare && eat('{')
    if (!bare && !implicit) need('(')
    const names = [id(true)]
    while (peek() !== ':') names.push(id(true))
    need(':')
    const domain = expr()
    if (!bare) need(implicit ? '}' : ')')
    return names.map(name=>({name,domain,implicit}))
  }
  function binders() {
    const params = []
    while (peek()==='(' || peek()==='{') params.push(...group())
    return params
  }
  function atom(expected) {
    if (eat('(')) { const e=expr(expected); need(')'); return e }
    const explicit=eat('@')
    const name=peek()
    if (!valid(name) && !known.has(name) && ![...catalog.values()].some(n=>name==='RealAnalysisI.'+n)) {
      throw Error('Unsupported Lean expression near '+(name??'the end of the file')+'.')
    }
    pos++
    return {kind:'ref',name,explicit}
  }
  function application(expected) {
    let left=atom(expected)
    while (peek()==='(' || peek()==='@' || valid(peek()) || known.has(peek())) {
      const argType = ['RealAnalysisI.ConvergesTo','RealAnalysisI.CauchySequence'].includes(known.get(left.name))
        ? pi('_',ref('Nat'),ref('Real')) : undefined
      left=app(left,atom(argType))
    }
    return left
  }
  function infix(expected,min=1) {
    let left=eat('¬') ? app(ref('Not'),infix(undefined,4)) : application(expected)
    while (binary.has(peek()) && binary.get(peek())[0]>=min) {
      const op=words[pos++]
      const [strength,name]=binary.get(op)
      const right=infix(undefined,strength+(strength>=4 ? 1 : 0))
      left=app(ref(name),left,right)
      if (op==='=' && peek()==='=') throw Error('Use one equality at a time.')
    }
    return left
  }
  function expr(expected) {
    if (eat('∀') || eat('forall')) {
      const params = binders()
      if (!params.length) params.push(...group(true))
      need(',')
      return wrap(pi, params, expr())
    }
    if (eat('fun') || eat('λ')) {
      const params=[]
      while (peek()!=='=>') {
        const groupParams = peek()==='(' || peek()==='{' ? group() : [{name:id(true)}]
        if (eat(':')) groupParams[0].domain=expr()
        for (const p of groupParams) {
          if (!p.domain && expected?.kind!=='pi') throw Error('Add an explicit type to the fun binder.')
          params.push({name:p.name,domain:p.domain??expected.domain,implicit:p.implicit??expected?.implicit})
          if (expected?.kind==='pi') expected=rename(expected.body,expected.name,p.name)
        }
      }
      if (!params.length) throw Error('Expected a function parameter.')
      need('=>')
      return wrap(lam, params, expr(expected))
    }
    const left=infix(expected)
    if (eat('→') || eat('->')) return pi('_',left,expr())
    return left
  }
  function proof(expected) {
    if (!eat('by')) return expr(expected)
    const params=[]
    while (eat('intro')) {
      do {
        if (expected?.kind!=='pi') throw Error('No more parameters to introduce.')
        const name=id(true)
        params.push({name,domain:expected.domain,implicit:expected.implicit})
        expected=rename(expected.body,expected.name,name)
      } while (valid(peek()) || peek()==='_')
      eat(';')
    }
    if (eat('rfl')) return wrap(lam,params,ref('rfl'))
    if (!eat('exact')) throw Error('This browser supports intro and exact. Try a direct proof term.')
    return wrap(lam, params, expr(expected))
  }
  if (statementOnly) {
    const type=expr()
    if (pos!==words.length) throw Error('Unexpected statement suffix.')
    return type
  }
  if (eat('import')) need('Lemma')
  if (eat('open')) need('RealAnalysisI')
  if (!eat('theorem') && !eat('lemma')) throw Error('Upload one theorem. Only the bundled Lean environment is available.')
  const name=id()
  const params=binders()
  need(':')
  const result=expr()
  need(':=')
  const body=proof(result)
  if (pos!==words.length) throw Error('Expected one complete theorem. Unexpected '+peek()+'.')
  return {name,type:wrap(pi,params,result),body:wrap(lam,params,body)}
}

// Resolve names for untyped fun and intro against the expected Pi telescope.
// Shadowing is rejected when lowering, so renaming cannot capture a variable.
function rename(e,from,to) {
  if (from==='_' || from===to) return e
  if (e.kind==='ref') return e.name===from ? {...e,name:to} : e
  if (e.kind==='app') return {...e,fn:rename(e.fn,from,to),arg:rename(e.arg,from,to)}
  if (e.name===to && to!=='_') throw Error('Use distinct binder names.')
  return {...e,domain:rename(e.domain,from,to),body:e.name===from ? e.body : rename(e.body,from,to)}
}

function print(e, precedence=0) {
  if (e.kind==='ref') return known.get(e.name)??e.name
  const paren = (s,p) => precedence>p ? '('+s+')' : s
  if (e.kind==='app' && ['Eq','add'].includes(e.fn.fn?.name)) {
    const symbol=e.fn.fn.name==='Eq'?' = ':' + '
    return '('+print(e.fn.arg,1)+symbol+print(e.arg,1)+')'
  }
  if (e.kind==='app') return paren(print(e.fn,1)+' '+print(e.arg,2),1)
  if (e.kind==='pi' && e.name==='_' && !e.implicit) return paren(print(e.domain,1)+' → '+print(e.body),0)
  const binder=(e.implicit?'{':'(')+e.name+' : '+print(e.domain)+(e.implicit?'}':')')
  return paren((e.kind==='pi'?'∀ ':'fun ')+binder+(e.kind==='pi'?', ':' => ')+print(e.body),0)
}

// Lean.Expr/1, with de Bruijn indices and backward references. No raw pointers,
// free variables, metavariables, import declarations or tactic source.
function encode(e, parents=[], expected) {
  const bytes=[...utf8.encode('Lean.Expr/1')], nodes=new Map(), used=new Set()
  const nat = n => n<128 ? [n] : [128+(n&127), ...nat(n>>>7)]
  function node(...fields) {
    const key=fields.join(',')
    if (!nodes.has(key)) {
      if (nodes.size>=512) throw Error('Too many expressions for one certificate.')
      nodes.set(key,nodes.size)
      bytes.push(...fields)
    }
    return nodes.get(key)
  }
  const domains = new Map()
  function constant(name,universes=[]) {
    const parts=name.split('.')
    return node(2,...parts.map(()=>1),0,...parts.flatMap(p=>[p.length,...utf8.encode(p)]),
      universes.length,...universes.flatMap(level=>level===1?[1,0]:[0]))
  }
  const apply=(f,...args)=>args.reduce((x,y)=>node(3,...nat(x),...nat(y)),f)
  function eqType(lhs,ctx) {
    const type=domains.get(lhs.name)
    if (!type || !['Nat','Real','Prop','ℕ','ℝ'].includes(type.name) && domains.get(type.name)?.name!=='Type') {
      throw Error('Use a typed variable on the left of equality.')
    }
    return visit(type,ctx)
  }
  function visit(term,ctx,expected) {
    if (term.kind==='ref') {
      const short=term.name.slice('RealAnalysisI.'.length)
      const name=term.name.startsWith('RealAnalysisI.') && [...catalog.values()].includes(short) ? short : term.name
      const i=ctx.lastIndexOf(name)
      if (i>=0) {
        if (i<parents.length) {
          if (!term.explicit && (parents[i].statement?.includes('∀ {') || (!isUpload(parents[i]) && parents[i].stage!==1))) {
            throw Error('Use @'+name+' with all implicit arguments supplied.')
          }
          used.add(i)
        }
        return node(0,...nat(ctx.length-1-i))
      }
      const c=known.get(name)
      if (!c) throw Error('Unknown name “'+name+'”. Select its certificate or check the file.')
      if (c==='Prop') return node(1,0)
      if (c==='Type') return node(1,1,0)
      if (c==='rfl') {
        if (expected?.fn?.fn?.name!=='Eq') throw Error('Use rfl for an equality between typed variables.')
        const lhs=expected.fn.arg
        return apply(constant('Eq.refl',[1]),eqType(lhs,ctx),visit(lhs,ctx))
      }
      return constant(c)
    }
    if (term.kind==='app') {
      const head=term.fn.fn
      if (head?.name==='add') {
        const real=constant('Real')
        const inst=apply(constant('instHAdd',[0]),real,constant('Real.instAdd'))
        return apply(constant('HAdd.hAdd',[0,0,0]),real,real,real,inst,visit(term.fn.arg,ctx),visit(term.arg,ctx))
      }
      if (head?.name==='Eq') {
        return apply(constant('Eq',[1]),eqType(term.fn.arg,ctx),visit(term.fn.arg,ctx),visit(term.arg,ctx))
      }
      if (['And.intro','Iff.intro'].includes(head?.name) && !head.explicit) {
        const family=head.name.split('.')[0]
        if (expected?.fn?.fn?.name!==family) throw Error('Supply the two propositions explicitly with @'+head.name+'.')
        const a=expected.fn.arg,b=expected.arg
        return apply(constant(head.name),visit(a,ctx),visit(b,ctx),
          visit(term.fn.arg,ctx,family==='And'?a:pi('_',a,b)),visit(term.arg,ctx,family==='And'?b:pi('_',b,a)))
      }
      if (['Or.inl','Or.inr','And.left','And.right','Iff.mp','Iff.mpr'].includes(term.fn.name) && !term.fn.explicit) {
        const family=term.fn.name.split('.')[0]
        const type=family==='Or' ? expected : domains.get(term.arg.name)
        if (type?.fn?.fn?.name!==family) throw Error('Supply the two propositions explicitly with @'+term.fn.name+'.')
        return apply(constant(term.fn.name),visit(type.fn.arg,ctx),visit(type.arg,ctx),visit(term.arg,ctx))
      }
      return apply(visit(term.fn,ctx),visit(term.arg,ctx))
    }
    if (term.name!=='_' && ctx.includes(term.name)) throw Error('Use distinct binder and lemma names.')
    const domain=visit(term.domain,ctx)
    if (term.name!=='_') domains.set(term.name,term.domain)
    const bodyType=term.kind==='lam' && expected?.kind==='pi' ? rename(expected.body,expected.name,term.name) : undefined
    const body=visit(term.body,[...ctx,term.name],bodyType)
    domains.delete(term.name)
    return node(term.kind==='pi'?5:4,0,Number(!!term.implicit),...nat(domain),...nat(body))
  }
  visit(e,parents.map(lemmaName),expected)
  if (used.size!==parents.length) throw Error('Use every selected lemma in the proof or remove it.')
  return new Uint8Array(bytes)
}

export function uploadTheorem(entry) {
  if (!isUpload(entry) || !valid(entry.name) || typeof entry.statement!=='string' || entry.statement.length>2048) {
    throw Error('Invalid uploaded Lean theorem.')
  }
  let type=parse(entry.statement,true)
  if (print(type)!==entry.statement) throw Error('Expected a canonical Lean statement.')
  const claim=encode(type)
  if (claim.length>2048) throw Error('Lean statement is too large.')
  const hypotheses=[]
  while (type.kind==='pi') {
    hypotheses.push((type.name==='_'?'':type.name+' : ')+print(type.domain))
    type=type.body
  }
  const result=print(type)
  return {claim,name:entry.name,slug:entry.name,short:entry.statement,result,hypotheses,
    statement:entry.statement,series:'Lean 4',explanation:'',originator:'Unknown',
    environment:'Lean 4.19 · bundled sequence definitions',axioms:'Pinned Lean environment'}
}

export function compileLean(source, parents=[]) {
  if (parents.length>3 || parents.some(e=>!lemmaName(e)) || new Set(parents.map(lemmaName)).size!==parents.length) {
    throw Error('Select up to three different compatible lemmas.')
  }
  const {name,type,body}=parse(source)
  if (parents.some(e=>lemmaName(e)===name)) throw Error('Choose a fresh theorem name.')
  const entry={track:3,stage:uploadStage,name,statement:print(type)}
  const {claim}=uploadTheorem(entry)
  const proof=encode(body,parents,type)
  return {name,statement:entry.statement,claim,proof}
}
