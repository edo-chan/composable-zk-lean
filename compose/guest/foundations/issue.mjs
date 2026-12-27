import {readFileSync,writeFileSync,mkdtempSync} from 'node:fs'
import {execFileSync} from 'node:child_process'
import {tmpdir} from 'node:os'
import {resolve,dirname,join} from 'node:path'
import {fileURLToPath} from 'node:url'
import {sign,prepare,verify,encode} from '../../site/public/certificate.js'

const here=dirname(fileURLToPath(import.meta.url))
const dir=mkdtempSync(join(tmpdir(),'lemma-issuance-'))
console.log('Output',dir)
const engine=resolve(process.argv[2])
const module=new WebAssembly.Module(readFileSync(resolve(here,'../../site/public/tools/check.wasm')))
const chain=[]
const keys=await crypto.subtle.generateKey('Ed25519',false,['sign','verify'])
for (const title of ['Reflexivity','Symmetry','Transitivity']){
 const stage=chain.length
 const {entry,header}=await prepare('Local example',keys.publicKey,chain,1)
 writeFileSync(dir+'/header.bin',header)
 const file=dir+'/'+stage+'.bin'
 execFileSync(engine,[String(stage),dir+'/header.bin',file,...stage?[dir+'/'+(stage-1)+'.bin']:[]],{cwd:here,stdio:'inherit'})
 const receipt=readFileSync(file)
 chain.push(await sign(entry,keys.privateKey,receipt))
 await verify({chain,receipt},module)
 const id=chain.at(-1).id
 writeFileSync(dir+'/'+id+'.lemma',encode({chain,receipt}))
 writeFileSync(dir+'/index.json',JSON.stringify(chain,null,2)+'\n')
 console.log('Verified',title,id)
}
