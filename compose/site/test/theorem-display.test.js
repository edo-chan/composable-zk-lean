import {test} from 'node:test'
import assert from 'node:assert/strict'
import {theorem} from '../public/theorems.js'

test('implication certificates show each premise in order and the full conclusion', () => {
  for (const [stage, hypotheses, result] of [
    [0, ['A → B', 'B → D'], 'A → D'],
    [1, ['A → B', 'B → D', 'D → E'], 'A → E'],
    [2, ['A → B', 'B → D', 'D → E', 'E → F'], 'A → F'],
  ]) {
    const topic = theorem({track:0, stage})
    assert.deepEqual(topic.hypotheses, hypotheses)
    assert.equal(topic.short, result)
    assert.equal(topic.statement.split('\n')[1], [...hypotheses.map(h => '(' + h + ')'), result].join(' → '))
  }
})

test('Leibniz equality uses no hypotheses for reflexivity and preserves the direction of each relation', () => {
  for (const [stage, hypotheses, result] of [
    [0, [], 'A ≈ A'],
    [1, ['A ≈ B'], 'B ≈ A'],
    [2, ['A ≈ B', 'B ≈ C'], 'A ≈ C'],
  ]) {
    const topic = theorem({track:1, stage})
    assert.deepEqual(topic.hypotheses, hypotheses)
    assert.equal(topic.short, result)
    assert.deepEqual([...topic.statement.matchAll(/P ([ABC]) → P ([ABC])/g)].map(([,x,y]) => x + ' ≈ ' + y), [...hypotheses, result])
  }
})

test('sequence certificates carry their exact hypotheses and trusted environment',()=>{
  const root=theorem({track:2,stage:0})
  const child=theorem({track:2,stage:1})
  assert.equal(root.slug,'tendstoIff')
  assert.equal(child.slug,'notTendstoOfFrequentError')
  assert.match(root.result,/∀ ε > 0/)
  assert.deepEqual(child.hypotheses,['ε > 0','∀ N, ∃ n ≥ N,\n|uₙ − a| ≥ ε'])
  assert.equal(child.short,'¬(uₙ → a)')
  assert.match(child.statement,/¬ Tendsto u atTop/)
  assert.equal(child.axioms,'propext, Classical.choice, Quot.sound')
  assert.match(child.environment,/Mathlib 4\.19\.0/)
  assert.throws(()=>theorem({track:2,stage:2}),/Unsupported/)
})
