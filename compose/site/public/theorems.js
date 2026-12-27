import {isUpload,uploadTheorem} from './lean.js'
import {graph} from './graph.js'
// Legacy image IDs live in verifier/src/receipt.rs. Graph IDs are pinned in graph.js.
import {analysisTheorems} from './analysis-theorems.js'
const implications = [
  ['Composition','Apply the first implication to reach B. Apply the second to reach D.'],
  ['Extending an implication','The cited theorem supplies A → D. Applying D → E gives the next step.'],
  ['Chaining implications','Use the cited result to reach E from A. The final implication takes E to F.'],
].map(([name,explanation],i)=>{
  const vars=['A','B','D','E','F'].slice(0,3+i)
  const hypotheses=vars.slice(1).map((v,j)=>vars[j]+' → '+v)
  const short='A → '+vars.at(-1)
  return {name,short,hypotheses,explanation,series:'Implication chain',source:'/examples/Export.lean',
    statement:'∀ ('+vars.join(' ')+' : Prop),\n'+hypotheses.map(h=>'('+h+')').join(' → ')+' → '+short}
})
const equality = [
  {name:'Reflexivity',short:'A ≈ A',hypotheses:[],
   statement:'∀ (A : Prop) (P : Prop → Prop), P A → P A',
   explanation:'Every proposition is equal to itself. Given a proof of a property of A, return that same proof.'},
  {name:'Symmetry',short:'B ≈ A',hypotheses:['A ≈ B'],
   statement:'∀ (A B : Prop),\n(∀ P : Prop → Prop, P A → P B) →\n∀ P : Prop → Prop, P B → P A',
   explanation:'Reflexivity gives A ≈ A. In the property “is equal to A”, replace the first A with B. This gives B ≈ A.'},
  {name:'Transitivity',short:'A ≈ C',hypotheses:['A ≈ B','B ≈ C'],
   statement:'∀ (A B C : Prop),\n(∀ P : Prop → Prop, P A → P B) →\n(∀ P : Prop → Prop, P B → P C) →\n∀ P : Prop → Prop, P A → P C',
   explanation:'Symmetry turns A ≈ B into B ≈ A. Replace B with A in the statement B ≈ C to obtain A ≈ C.'},
].map(item=>({...item,series:'Leibniz equality',source:'/examples/foundations/Export.lean',
  notation:'A ≈ B means that every property of A also holds for B.'}))

const sequences = [
  {...analysisTheorems[0], hypotheses:['u : ℕ → ℝ', 'a ∈ ℝ'], citationLabel:'ε–N criterion',
   result:'uₙ → a ⇔\n∀ ε > 0, ∃ N, ∀ n ≥ N,\n|uₙ − a| < ε'},
  {slug:'notTendstoOfFrequentError', name:'Ruling out a limit', short:'¬(uₙ → a)',
   hypotheses:['ε > 0', '∀ N, ∃ n ≥ N,\n|uₙ − a| ≥ ε'],
   statement:'∀ {u : ℕ → ℝ} {a ε : ℝ}, 0 < ε →\n(∀ N : ℕ, ∃ n ≥ N, ¬ |u n - a| < ε) →\n¬ Tendsto u atTop (𝓝 a)',
   explanation:'Every tail has a term outside the same open ε-ball about a. This rules out a as the limit.'},
].map(item=>({...item,series:'Real Analysis I',source:'/examples/analysis/Sequences.lean',
  axioms:'propext, Classical.choice, Quot.sound',
  environment:'Lean 4.19.0 · Mathlib 4.19.0 · pinned imports checked on desktop'}))

export function theorem(entry) {
  if (isUpload(entry)) {
    const {claim,...topic}=uploadTheorem(entry)
    return topic
  }
  const {track=0,stage}=entry
  const result=track===3 && graph[stage] ? {
    ...analysisTheorems[stage],series:'Real Analysis I',source:'/examples/graph/Sequences.lean',
    axioms:sequences[0].axioms, environment:sequences[0].environment
  } : [implications,equality,sequences][track]?.[stage]
  if (!result) throw new Error('Unsupported theorem.')
  // The name of an equality principle does not establish who proved its properties.
  return {...result,originator:'Unknown'}
}
// The signed label on these specific examples is a role in a tutorial.
const tutorialIds=new Set([
  '4f3553846b6ddd03f5a79aa6ae281b2df79b94f1b2830d53f16d24ce87da5bc4',
  '59fba8d8db6842a32f9585501178109418f950d5695741faad03ff8872204721',
  'f9fadca75354471301c54d28844ad841a1d802dc9724915531361982053f8e46',
])
export function issuerLabel(row) {
  return tutorialIds.has(row.id) ? null : row.author
}
