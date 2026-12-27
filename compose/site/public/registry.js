import {digest, maxSize, maxBundleSize, verifyRecord, ancestry, encode} from './certificate.js'

export const partSize = 3 * 1024 * 1024
export const origin = 'https://lemma.edochan.dev'
export const tokenPrompt = 'Sign in with Google at '+origin+'/tools.html and set a fresh 15-minute LEMMA_TOKEN in the process environment. Restart the MCP server after changing it.'
export async function request(url, {token, ...options} = {}) {
  const headers = new Headers(options.headers)
  if (token !== undefined) {
    if (!url.startsWith(origin+'/')) throw new Error('Refusing to send a personal token to another origin.')
    if (!/^[\w.-]{1,2048}$/.test(token)) throw new Error(tokenPrompt)
    headers.set('Authorization','Bearer '+token)
  }
  const response = await fetch(url,{signal:AbortSignal.timeout(55000),...options,headers,credentials:'same-origin',redirect:'error'})
  if (token && response.status===401) throw new Error(tokenPrompt)
  if (!response.ok) {
    const info = await response.json().catch(()=>null)
    throw new Error(info?.error || 'The library did not answer. Please try again.')
  }
  return response
}

export async function fetchFile(base, id, token, {signal,onProgress} = {}) {
  const read = url => request(url,{token,signal:signal ? AbortSignal.any([signal,AbortSignal.timeout(55000)]) : AbortSignal.timeout(55000)})
  if (!/^[0-9a-f]{64}$/.test(id)) throw new Error('Enter the full certificate ID.')
  const info = await (await read(base+'/api/certificates?id='+id)).json()
  if (info.example === true && info.chain) return fetchGraph(base,id,read,info.chain,onProgress)
  if (info.example === true) {
    const response = await read(base+'/examples/'+id+'.lemma')
    const bytes = new Uint8Array(await response.arrayBuffer())
    onProgress?.(bytes.length,bytes.length)
    return bytes
  }
  if (!Number.isInteger(info.size) || info.size < 1 || info.size>maxSize) throw new Error('Invalid certificate size.')
  const bytes = new Uint8Array(info.size)
  for(let offset=0; offset<info.size; offset+=partSize) {
    const part = await read(base+'/api/certificates?id='+id+'&part='+(offset/partSize))
    const chunk = new Uint8Array(await part.arrayBuffer())
    if (chunk.length !== Math.min(info.size-offset,partSize)) throw new Error('Incomplete download.')
    bytes.set(chunk,offset)
    onProgress?.(offset+chunk.length,info.size)
  }
  return bytes
}

export async function submit(base, bytes, token) {
  if (bytes.length>maxSize) throw new Error('This file exceeds the 48 MiB publication limit. Keep the local certificate.')
  const hash = await digest(bytes)
  const headers = {'Content-Type':'application/octet-stream','X-Lemma':'1'}
  for (let offset=0; offset<bytes.length; offset+=partSize) {
    await request(base+'/api/certificates?hash='+hash+'&part='+(offset/partSize),{
      method:'POST',headers,token,body:bytes.subarray(offset,offset+partSize)
    })
  }
  return (await (await request(base+'/api/certificates?hash='+hash,{method:'POST',headers,token})).json()).id
}

// Static examples store each shared ancestor once. Rebuild the portable file on demand.
// This authenticates the manifest and bytes. Callers still verify the STARKs locally.
async function fetchGraph(base,id,read,chain,onProgress) {
  if (!Array.isArray(chain) || chain.length>32 || chain.at(-1)?.id!==id) throw new Error('Invalid certificate list.')
  const records=new Map()
  let size=0
  for (const entry of chain) {
    if (!Array.isArray(entry?.parentIds) || records.has(entry.id)) throw new Error('Invalid certificate list.')
    await verifyRecord(entry,entry.parentIds.map(parent=>records.get(parent)))
    size+=entry.size
    if(size>maxBundleSize) throw new Error('Certificate is too large.')
    records.set(entry.id,entry)
  }
  if (ancestry(records,chain.at(-1)).length!==chain.length) throw new Error('Unrelated citation.')
  const receipt=new Uint8Array(size)
  const block=32*1024*1024
  let offset=0
  for(const entry of chain) {
    for(let start=0;start<entry.size;start+=block) {
      const response=await read(base+'/examples/graph/'+entry.id+'-'+(start/block)+'.bin')
      const chunk=new Uint8Array(await response.arrayBuffer())
      if (chunk.length!==Math.min(block,entry.size-start)) throw new Error('Incomplete download.')
      receipt.set(chunk,offset+start)
      onProgress?.(offset+start+chunk.length,size)
    }
    if (await digest(receipt.subarray(offset,offset+entry.size))!==entry.receiptHash) throw new Error('Receipt digest mismatch.')
    offset+=entry.size
  }
  return encode({chain,receipt})
}
