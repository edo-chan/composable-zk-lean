import test from 'node:test'
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {graph} from '../public/graph.js'
import {ancestry,compose,decode,encode,prepareGraph,sign,verify,verifyRecord} from '../public/certificate.js'
import {fetchFile} from '../public/registry.js'

// Synthetic framing exercises selection and signatures only. The real verifier
// must reject every one of these records, even with valid issuer signatures.
const keys=await crypto.subtle.generateKey('Ed25519',false,['sign','verify'])
const module=new WebAssembly.Module(readFileSync('public/tools/check.wasm'))
const entries=new Map()
const bundles=new Map()
for (const [stage,claim] of Object.entries(graph)) {
  const parents=claim.parents.map(p=>entries.get(p))
  const {entry}=await prepareGraph('Fixture',keys.publicKey,Number(stage),parents)
  const bytes=Uint8Array.of(1,0,0,0,Number(stage))
  const signed=await sign(entry,keys.privateKey,bytes)
  entries.set(Number(stage),signed)
  bundles.set(Number(stage),compose(claim.parents.map(p=>bundles.get(p)),signed,bytes))
}

test('the 19 declarations carry exactly 17 ordered citations including the shared branch',async()=>{
  assert.equal(entries.size,19)
  assert.equal([...entries.values()].reduce((n,e)=>n+e.parentIds.length,0),17)
  assert.deepEqual(bundles.get(22).chain.map(e=>e.stage),[17,10,11,18,21,22])
  assert.deepEqual(bundles.get(20).chain.map(e=>e.stage),[10,11,17,18,20])
  for (const [stage,bundle] of bundles) {
    const entry=entries.get(stage)
    await verifyRecord(entry,graph[stage].parents.map(p=>entries.get(p)))
    assert.equal(bundle.receipt.length,bundle.chain.length*5)
    assert.deepEqual(decode(encode(bundle)),bundle)
  }
  await assert.rejects(verify(bundles.get(22),module),/STARK verification failed/)
})

test('a correct statement under another issuer or in the wrong position cannot replace a signed dependency',async()=>{
  const child=entries.get(4)
  const left=entries.get(2),right=entries.get(3)
  const wrong=await prepareGraph('Different issuer',keys.publicKey,2,[])
  const other=await sign(wrong.entry,keys.privateKey,Uint8Array.of(1,0,0,0,2))
  await assert.rejects(verifyRecord(child,[other,right]),/different dependency/)
  await assert.rejects(verifyRecord(child,[right,left]),/out-of-order/)
  await assert.rejects(verifyRecord({...child,parentIds:[other.id,right.id]},[other,right]),/signature/)
  assert.throws(()=>ancestry(new Map([[left.id,left]]),child),/dependency/)
})

test('the registry reassembles shared ancestors once, checks lengths and rejects an extra branch',async t=>{
  const expected=bundles.get(22)
  const leaf=expected.chain.at(-1)
  const lookup=new Map(expected.chain.map(e=>['/examples/graph/'+e.id+'-0.bin',e.stage]))
  let chain=expected.chain
  let corrupt=false
  const requests=[]
  t.mock.method(globalThis,'fetch',async path=>{
    if(path==='/api/certificates?id='+leaf.id)return Response.json({example:true,chain})
    const stage=lookup.get(path)
    assert.notEqual(stage,undefined)
    requests.push(stage)
    return new Response(corrupt ? Uint8Array.of(0) : Uint8Array.of(1,0,0,0,stage))
  })
  const progress=[]
  const file=await fetchFile('',leaf.id,undefined,{onProgress:(loaded,total)=>progress.push([loaded,total])})
  assert.deepEqual(file,encode(expected))
  assert.deepEqual(progress,expected.chain.map((_,i)=>[(i+1)*5,expected.receipt.length]))
  assert.deepEqual(requests,[17,10,11,18,21,22])
  corrupt=true
  await assert.rejects(fetchFile('',leaf.id),/Incomplete download/)
  chain=[entries.get(1),...expected.chain]
  await assert.rejects(fetchFile('',leaf.id),/Unrelated citation/)
  chain=expected.chain.slice(1)
  await assert.rejects(fetchFile('',leaf.id),/dependency/)
})

test('prepared checks bind the program to the theorem, signature and citations',async()=>{
  const {preparedShift} = await import('../public/certificate.js')
  const {image}=preparedShift
  const direct=[entries.get(1),entries.get(4)]
  const createdAt=entries.get(5).createdAt
  const regular=await prepareGraph('Fixture',keys.publicKey,5,direct,createdAt)
  const fast=await prepareGraph('Fixture',keys.publicKey,5,direct,createdAt,image)
  assert.notDeepEqual(fast.header.subarray(0,32),regular.header.subarray(0,32))
  assert.deepEqual(fast.header.subarray(32),regular.header.subarray(32))
  assert.deepEqual(fast.parents,regular.parents)
  const record=await sign(fast.entry,keys.privateKey,Uint8Array.of(1,0,0,0,0))
  await verifyRecord(record,direct)
  const {program,...stripped}=record
  await assert.rejects(verifyRecord(stripped,direct),/signature/)
  await assert.rejects(verifyRecord({...entries.get(5),program},direct),/signature/)
  await assert.rejects(verifyRecord({...record,program:'0'.repeat(64)},direct),/Unknown program/)
  await assert.rejects(verifyRecord({...entries.get(0),program},[]),/Unknown program/)
  await assert.rejects(verifyRecord(record,direct.slice().reverse()),/out-of-order/)
})

if (process.env.LEMMA_PREPARED_IMAGE) {
  test('the locally built prepared image matches the verifier pin',async()=>{
    const {preparedShift,digest}=await import('../public/certificate.js')
    assert.equal(await digest(readFileSync(process.env.LEMMA_PREPARED_IMAGE)),preparedShift.guestHash)
  })
}
