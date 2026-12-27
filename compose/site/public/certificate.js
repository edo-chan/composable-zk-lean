import {isUpload, lemmaName, uploadGuest, uploadStage, uploadTheorem} from './lean.js'
import {graph} from './graph.js'

const utf8 = new TextEncoder()
const message = (...fields) => utf8.encode(JSON.stringify(fields))
export const hex = bytes => Array.from(bytes, n => n.toString(16).padStart(2, '0')).join('')
export const digest = async bytes => hex(new Uint8Array(await crypto.subtle.digest('SHA-256', bytes)))
export const fromHex = str => Uint8Array.from(str.match(/../g), x => parseInt(x, 16))
export const maxSize = 48 * 1024 * 1024
export const maxBundleSize = 1024 * 1024 * 1024
const legacyLimit = 24 * 1024 * 1024
const label = /^[\p{L}\p{M}\p{N} .’'_-]{1,48}$/u

export function validateAuthor(author) {
  if (typeof author !== 'string' || author !== author.normalize().trim() || !label.test(author) || !/[\p{L}\p{N}]/u.test(author)) {
    throw new Error('Use 1–48 letters, numbers, spaces, periods, apostrophes, underscores or hyphens for the issuer.')
  }
}

export async function prepare(author, publicKey, chain, track = chain[0]?.track ?? 0) {
  if (![0,1,2].includes(track) || chain.some(e=>(e.track??0)!==track)) throw new Error('Different theorem collections cannot be mixed.')
  validateAuthor(author)
  if (chain.length >= (track===2 ? 2 : 3)) throw new Error('This certificate already contains the final step.')
  const key = new Uint8Array(await crypto.subtle.exportKey('raw', publicKey))
  const entry = {
    ...(track ? {track} : {}), stage: chain.length, author, publicKey: hex(key), keyId: await digest(key),
    parentId: chain.at(-1)?.id ?? null, createdAt: new Date().toISOString()
  }
  const header = new Uint8Array(128)
  header.set(await journalHeader(entry))
  if (chain.length) header.set(await journalHeader(chain.at(-1)), 64)
  return {entry, header}
}

async function journalHeader({author, keyId, createdAt, parentId, track}) {
  const data = new Uint8Array(64)
  data.set(fromHex(await digest(message(track===2 ? 'lemma/author/sequences/1' : track===1 ? 'lemma/author/leibniz/1' : 'lemma/author/1', author, keyId, createdAt))))
  if (parentId) data.set(fromHex(parentId), 32)
  return data
}

// The prepared program has the same conclusion and parent images. Its ID
// enters both the signed message and the guest's public issuer commitment.
// Legacy records omit program and keep their original verification path.
export const preparedShift = Object.freeze({
  stage: 5,
  image: '42b1fa77a4c78cb36926c1c7307f4f8585ca56a4a73fe35a305fbf2c5f30b6c9',
  guestHash: '0ad325cd8582b0ae60a1af8dfaca2dabc69ecd503926403eec6110845224ab84',
})

function graphImage(e) {
  if (isUpload(e) && !Object.hasOwn(e,'program')) return uploadGuest.image
  if (!Object.hasOwn(e,'program')) return graph[e.stage].image
  if (e.stage!==preparedShift.stage || e.program!==preparedShift.image) {
    throw new Error('Unknown program for this theorem.')
  }
  return preparedShift.image
}

function signedFields(e) {
  if (isUpload(e)) return message('lemma/issue/lean/1',graphImage(e),e.name,e.statement,e.widths,e.author,e.keyId,e.parentIds,e.createdAt,e.receiptHash,e.size)
  if(e.track===3) return message('lemma/issue/graph/1',e.stage,graphImage(e),e.author,e.keyId,e.parentIds,e.createdAt,e.receiptHash,e.size)
  return message(e.track===2 ? 'lemma/issue/sequences/1' : e.track===1 ? 'lemma/issue/leibniz/1' : 'lemma/issue/1', e.stage, e.author, e.keyId, e.parentId, e.createdAt, e.receiptHash)
}

export async function sign(entry, privateKey, receipt) {
  const fields = {...entry, ...(entry.track===3?{size:receipt.length}:{}), receiptHash: await digest(receipt)}
  const signature = hex(new Uint8Array(await crypto.subtle.sign('Ed25519', privateKey, signedFields(fields))))
  const id = await digest(message('lemma/id/1', fields.keyId, signature))
  return {...fields, signature, id}
}

export function encode({chain,receipt}) {
  const dag=chain[0]?.track===3
  const data = message(dag?'lemma/2':'lemma/1', chain)
  if (data.length > (dag?65536:8192) || data.length + receipt.length + 4 > (dag?maxBundleSize:chain[0]?.track===2 ? maxSize : legacyLimit)) throw new Error('Certificate is too large.')
  const output = new Uint8Array(4 + data.length + receipt.length)
  new DataView(output.buffer).setUint32(0, data.length, true)
  output.set(data, 4)
  output.set(receipt, 4 + data.length)
  return output
}

const hashPattern = /^[0-9a-f]{64}$/
export function decode(bytes) {
  if (bytes.length < 8 || bytes.length > maxBundleSize) throw new Error('Invalid .lemma file size.')
  const start = 4 + new DataView(bytes.buffer,bytes.byteOffset,4).getUint32(0,true)
  if (start > 65540 || start >= bytes.length) throw new Error('Invalid .lemma header.')
  const data = JSON.parse(new TextDecoder('utf-8',{fatal:true}).decode(bytes.subarray(4,start)))
  if (Array.isArray(data) && data.length===2 && data[0]==='lemma/2' && Array.isArray(data[1]) &&
      data[1].length>=1 && data[1].length<=32 && data[1].every(e=>e?.track===3)) {
    return {chain:data[1],receipt:bytes.subarray(start)}
  }
  if (start>8196 || bytes.length>maxSize || !Array.isArray(data) || data.length !== 2 || data[0] !== 'lemma/1' ||
      !Array.isArray(data[1]) || data[1].length < 1 || data[1].length > 3 || data[1][0]?.track===3) {
    throw new Error('Expected a Lemma certificate with one to three steps.')
  }
  return {chain:data[1],receipt:bytes.subarray(start)}
}

export async function verify({chain, receipt}, module, extract = chain.length-1) {
  if (chain[0]?.track===3) return verifyGraph(chain,receipt,module,extract)
  if (!Number.isInteger(extract) || extract < 0 || extract >= chain.length || chain.length > 3) throw new Error('Unknown citation.')
  const track = chain[0]?.track ?? 0
  if (![0,1,2].includes(track) || (track===2 && chain.length>2)) throw new Error('Malformed theorem selection.')
  const fields = 'author,createdAt,id,keyId,parentId,publicKey,receiptHash,signature,stage' + (track?',track':'')
  const records = new Uint8Array(chain.length * 96)
  for (const [i,e] of chain.entries()) {
    if (!e || typeof e !== 'object' || Object.keys(e).sort().join() !== fields || ((e.track??0) !== track) ||
        ![e.keyId,e.publicKey,e.receiptHash,e.id].every(s=>typeof s==='string' && hashPattern.test(s)) ||
        typeof e.signature!=='string' || !/^[a-f0-9]{128}$/.test(e.signature) || typeof e.createdAt!=='string' ||
        e.createdAt.length!==24 || new Date(e.createdAt).toISOString()!==e.createdAt ||
        e.stage !== i || e.parentId !== (i === 0 ? null : chain[i-1].id)) throw new Error('Malformed or out-of-order citation.')
    validateAuthor(e.author)
    const key = fromHex(e.publicKey)
    if (await digest(key) !== e.keyId) throw new Error('Signing key fingerprint mismatch.')
    const issuer = await crypto.subtle.importKey('raw',key,'Ed25519',false,['verify'])
    if (!await crypto.subtle.verify('Ed25519', issuer, fromHex(e.signature), signedFields(e)) ||
        await digest(message('lemma/id/1',e.keyId,e.signature)) !== e.id) throw new Error('Invalid issuer signature.')
    records.set(await journalHeader(e),i*96)
    records.set(fromHex(e.receiptHash),i*96+64)
  }
  if (receipt.length+records.length > (track===2 ? maxSize : legacyLimit) || await digest(receipt)!==chain.at(-1).receiptHash) throw new Error('Receipt digest mismatch.')
  const {memory,buffer,check} = new WebAssembly.Instance(module).exports
  const ptr=buffer()
  const input=new Uint8Array(memory.buffer,ptr,records.length+receipt.length)
  input.set(records)
  input.set(receipt,records.length)
  // Selectors 1–3 and 4–6 stay stable. Only 7 and 8 have pinned analysis claims.
  const size=check(input.length,chain.length+3*track,extract)
  if (!size) throw new Error('The STARK, theorem or signed citation did not verify.')
  const result=new Uint8Array(memory.buffer,ptr,size).slice()
  if (await digest(result)!==chain[extract].receiptHash) throw new Error('Embedded receipt mismatch.')
  return {chain:chain.slice(0,extract+1),receipt:result}
}

// Graph records sign the direct certificate IDs in the same order as the Lean binders.
// Each node appears once in a portable bundle, even when multiple branches cite it.
function concat(parts) {
  const size=parts.reduce((n,p)=>n+p.length,0)
  if (size>maxBundleSize) throw new Error('Certificate is too large.')
  const bytes=new Uint8Array(size)
  let offset=0
  for (const part of parts) { bytes.set(part,offset); offset+=part.length }
  return bytes
}
function prefix(size) {
  const bytes=new Uint8Array(4)
  new DataView(bytes.buffer).setUint32(0,size,true)
  return bytes
}
function assertParents(stage,parents) {
  if (stage===uploadStage) {
    if (parents.length>3 || parents.some(p=>!lemmaName(p) || !hashPattern.test(p.id)) ||
        new Set(parents.map(lemmaName)).size!==parents.length) throw Error('Invalid Lean citations.')
    return
  }
  if (!Number.isInteger(stage) || !graph[stage] || parents.length!==graph[stage].parents.length ||
    parents.some((p,i)=>p?.track!==3 || p.stage!==graph[stage].parents[i] || !hashPattern.test(p.id))) {
    throw new Error('Missing or out-of-order theorem dependency.')
  }
}
async function graphHeader(e) {
  if (isUpload(e)) {
    const key=await digest(message('lemma/author/lean/1',graphImage(e),e.name,e.statement,e.widths,e.author,e.keyId,e.createdAt))
    const framing=new Uint8Array(32)
    framing.set([e.parentIds.length,...e.widths])
    return concat([fromHex(key),framing,...e.parentIds.map(fromHex)])
  }
  const key=await digest(message('lemma/author/graph/1',e.stage,graphImage(e),e.author,e.keyId,e.createdAt))
  return concat([fromHex(key),...e.parentIds.map(fromHex)])
}
async function nodeClaim(e) {
  if (isUpload(e)) return {image:fromHex(graphImage(e)),journal:concat([await graphHeader(e),uploadTheorem(e).claim])}
  const {claim}=graph[e.stage]
  return {image:fromHex(graphImage(e)),journal:concat([await graphHeader(e),fromHex(claim)])}
}

function widths(direct) {
  return direct.map(p=>(isUpload(p)?2:1)+p.parentIds.length)
}

export async function prepareUpload(author,publicKey,direct,{name,statement,proof}) {
  validateAuthor(author)
  assertParents(uploadStage,direct)
  const key=new Uint8Array(await crypto.subtle.exportKey('raw',publicKey))
  const entry={track:3,stage:uploadStage,name,statement,widths:widths(direct),author,
    publicKey:hex(key),keyId:await digest(key),parentIds:direct.map(e=>e.id),createdAt:new Date().toISOString()}
  const {claim}=uploadTheorem(entry)
  const parents=await Promise.all(direct.map(nodeClaim))
  const parts=parents.slice().reverse().flatMap(p=>[p.image,prefix(p.journal.length),p.journal])
  const body=concat([prefix(claim.length),claim,...parts,proof])
  if (body.length>16384) throw Error('This proof and its citations exceed 16 KiB.')
  return {entry,header:await graphHeader(entry),parents,term:concat([prefix(body.length),body])}
}

export async function prepareGraph(author,publicKey,stage,direct,createdAt=new Date().toISOString(),program) {
  validateAuthor(author)
  assertParents(stage,direct)
  const key=new Uint8Array(await crypto.subtle.exportKey('raw',publicKey))
  const entry={track:3,stage,author,publicKey:hex(key),keyId:await digest(key),parentIds:direct.map(e=>e.id),createdAt}
  if (program!==undefined) entry.program=program
  const header=concat(await Promise.all([entry,...direct].map(graphHeader)))
  return {entry,header,parents:await Promise.all(direct.map(nodeClaim))}
}

export async function verifyRecord(e,direct) {
  const fields = isUpload(e) ? 'author,createdAt,id,keyId,name,parentIds,publicKey,receiptHash,signature,size,stage,statement,track,widths' :
    'author,createdAt,id,keyId,parentIds,' + (Object.hasOwn(e??{},'program') ? 'program,' : '') +
    'publicKey,receiptHash,signature,size,stage,track'
  if (e?.track!==3 || Object.keys(e).sort().join()!==fields ||
      !Array.isArray(e.parentIds) || e.parentIds.length!==direct.length ||
      ![e.keyId,e.publicKey,e.receiptHash,e.id,...e.parentIds].every(s=>typeof s==='string' && hashPattern.test(s)) ||
      typeof e.signature!=='string' || !/^[a-f0-9]{128}$/.test(e.signature) ||
      typeof e.createdAt!=='string' || e.createdAt.length!==24 || new Date(e.createdAt).toISOString()!==e.createdAt ||
      !Number.isSafeInteger(e.size) || e.size<=4 || e.size>maxBundleSize) throw new Error('Malformed graph certificate.')
  assertParents(e.stage,direct)
  if (isUpload(e)) {
    uploadTheorem(e)
    if (!Array.isArray(e.widths) || e.widths.length!==direct.length ||
        widths(direct).some((n,i)=>n!==e.widths[i]) || direct.some(p=>lemmaName(p)===e.name)) {
      throw Error('Invalid Lean citation framing.')
    }
  }
  if (direct.some((p,i)=>p.id!==e.parentIds[i])) throw new Error('Certificate cites a different dependency.')
  validateAuthor(e.author)
  const key=fromHex(e.publicKey)
  if (await digest(key)!==e.keyId) throw new Error('Signing key fingerprint mismatch.')
  const issuer=await crypto.subtle.importKey('raw',key,'Ed25519',false,['verify'])
  if (!await crypto.subtle.verify('Ed25519',issuer,fromHex(e.signature),signedFields(e)) ||
      await digest(message('lemma/id/1',e.keyId,e.signature))!==e.id) throw new Error('Invalid issuer signature.')
}

// Caller must already have verified the direct parents. The wasm verifier checks
// every segment transition, final result and ordered assumption against these claims.
export async function verifyNode(e,receipt,direct,module) {
  await verifyRecord(e,direct)
  if (receipt.length!==e.size || await digest(receipt)!==e.receiptHash) throw new Error('Receipt digest mismatch.')
  const claims=await Promise.all([e,...direct].map(nodeClaim))
  const context=concat(claims.flatMap(({image,journal})=>[image,prefix(journal.length),journal]))
  const {memory,buffer,check_segment}=new WebAssembly.Instance(module).exports
  const ptr=buffer()
  let pre=claims[0].image
  const data=new DataView(receipt.buffer,receipt.byteOffset,receipt.length)
  for(let i=0,offset=0;offset<receipt.length;i++) {
    if (offset+4>receipt.length) throw new Error('Incomplete receipt.')
    const size=data.getUint32(offset,true)
    offset+=4
    const length=32+context.length+size
    if (!size || length>1048576 || offset+size>receipt.length) throw new Error('Invalid segment size.')
    const input=new Uint8Array(memory.buffer,ptr,length)
    input.set(pre)
    input.set(context,32)
    input.set(receipt.subarray(offset,offset+size),32+context.length)
    offset+=size
    if (check_segment(length,i,Number(offset===receipt.length),direct.length)!==1) throw new Error('STARK verification failed for segment '+(i+1)+'.')
    pre=new Uint8Array(memory.buffer,ptr,32).slice()
  }
}
export function dependencies(entry) {
  return entry.track===3 ? entry.parentIds : entry.parentId ? [entry.parentId] : []
}
export function ancestry(records,leaf) {
  const seen=new Set()
  const chain=[]
  function visit(e) {
    if (!e || e.track!==3 || !Array.isArray(e.parentIds)) throw new Error('Missing theorem dependency.')
    if (seen.has(e.id)) return
    seen.add(e.id)
    if(seen.size>32) throw new Error('Too many dependencies.')
    const direct=e.parentIds.map(id=>records.get(id))
    assertParents(e.stage,direct)
    direct.forEach(visit)
    chain.push(e)
  }
  visit(leaf)
  return chain
}

export function compose(bundles,entry,bytes) {
  const records=new Map(), parts=new Map()
  for (const {chain,receipt} of bundles) {
    let offset=0
    for (const e of chain) {
      records.set(e.id,e)
      parts.set(e.id,receipt.subarray(offset,offset+e.size))
      offset+=e.size
    }
  }
  const chain=ancestry(records,entry)
  parts.set(entry.id,bytes)
  return {chain,receipt:concat(chain.map(e=>parts.get(e.id)))}
}

async function verifyGraph(chain,receipt,module,extract) {
  if (!Number.isInteger(extract) || extract<0 || extract>=chain.length || chain.length>32 || receipt.length>maxBundleSize) throw new Error('Unknown citation.')
  const records=new Map(), parts=new Map()
  let offset=0
  for(const e of chain) {
    if (!Array.isArray(e?.parentIds) || records.has(e.id)) throw new Error('Malformed or repeated citation.')
    const bytes=receipt.subarray(offset,offset+e.size)
    await verifyNode(e,bytes,e.parentIds.map(id=>records.get(id)),module)
    offset+=e.size
    records.set(e.id,e)
    parts.set(e.id,bytes)
  }
  if (offset!==receipt.length || ancestry(records,chain.at(-1)).length!==chain.length) throw new Error('Extraneous certificate data.')
  if (extract===chain.length-1) return {chain,receipt}
  const selected=ancestry(records,chain[extract])
  return {chain:selected,receipt:concat(selected.map(e=>parts.get(e.id)))}
}
