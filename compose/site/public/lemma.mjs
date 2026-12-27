#!/usr/bin/env node
import {open,readFile,writeFile} from 'node:fs/promises'
import {constants,existsSync,realpathSync} from 'node:fs'
import {fileURLToPath} from 'node:url'
import {decode,verify,encode,maxSize,maxBundleSize} from './certificate.js'
import {fetchFile,submit,request,origin,tokenPrompt} from './registry.js'

const module=new WebAssembly.Module(await readFile(new URL('./tools/check.wasm',import.meta.url)))
import {theorem} from './theorems.js'

function details(row) {
  const {author,id,keyId,parentId}=row
  const {statement,name,series}=theorem(row)
  const citations=row.track===3 ? {track:3,stage:row.stage,parentIds:row.parentIds} : {parentId}
  return {author,id,keyId,...citations,theorem:statement.replaceAll('\n',' '),name,series}
}
export async function inspect(file,index,limit=maxBundleSize) {
  const source=await open(file,constants.O_RDONLY|constants.O_NOFOLLOW|constants.O_NONBLOCK)
  try {
    const stat=await source.stat()
    if (!stat.isFile()||stat.size>maxBundleSize) throw new Error('Choose a .lemma file of at most 1 GiB.')
    if (stat.size>limit) throw new Error('This file exceeds the 48 MiB publication limit. Keep the local certificate.')
    return await verify(decode(await source.readFile()),module,index)
  } finally {await source.close()}
}

export function describe({chain}) {
  return chain.map(details)
}

function personalToken() {
  const token=process.env.LEMMA_TOKEN
  if(!token) throw new Error(tokenPrompt)
  return token
}

export async function list() {
  return (await (await request(origin+'/api/certificates',{token:personalToken()})).json()).map(details)
}

export async function download(id,file) {
  const bundle=await verify(decode(await fetchFile(origin,id,personalToken())),module)
  if (bundle.chain.at(-1).id!==id) throw new Error('Downloaded ID mismatch.')
  await writeFile(file,encode(bundle),{flag:'wx',mode:0o600})
  return describe(bundle)
}

export async function publish(bundle) {
  const id=await submit(origin,encode(bundle),personalToken())
  if (id!==bundle.chain.at(-1).id) throw new Error('Registry returned a different certificate.')
  return origin+'/library.html?certificate='+id
}

if (process.argv[1] && existsSync(process.argv[1]) && fileURLToPath(import.meta.url)===realpathSync(process.argv[1])) {
  try {
    const [cmd,input,arg,out]=process.argv.slice(2)
    let result
    if (cmd==='list') result=await list()
    else if(cmd==='get' && arg) result=await download(input,arg)
    else if(cmd==='verify' && input) result=describe(await inspect(input))
    else if(cmd==='extract' && out && /^(0|[1-9][0-9]?)$/.test(arg) && Number(arg)<32) {
      const bundle=await inspect(input,Number(arg))
      await writeFile(out,encode(bundle),{flag:'wx',mode:0o600})
      result=describe(bundle)
    } else if(cmd==='submit' && input) result=await publish(await inspect(input,undefined,maxSize))
    else throw new Error('npm run lemma -- list | get ID FILE | verify FILE | extract FILE INDEX OUTPUT | submit FILE')
    console.log(JSON.stringify(result,null,2))
  } catch(error) {console.error(error.message);process.exitCode=1}
}
