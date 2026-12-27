import {test} from 'node:test'
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {analysisTheorems} from '../public/analysis-theorems.js'

const source = readFileSync(new URL('../public/analysis/Sequences.lean', import.meta.url), 'utf8')

test('Real Analysis I indexes the 25 theorems in declaration order, excluding definitions', () => {
  const slugs = Array.from(source.matchAll(/^theorem (\w+)\b/gm), match => match[1])
  assert.equal(slugs.length, 25)
  assert.deepEqual(analysisTheorems.map(item => item.slug), slugs)
  for (const item of analysisTheorems) {
    assert.equal(item.series, 'Real Analysis I')
    assert.equal(item.source, '/analysis/Sequences.lean')
    assert.equal(item.originator, 'Unknown')
    for (const key of ['name', 'short', 'hypotheses', 'explanation']) {
      assert.match(item[key], /\S/, item.slug + ' ' + key)
    }
  }
})

test('every statement matches its Lean contract including implicit arguments', () => {
  // The final section of Sequences.lean checks each fully quantified type against its proof.
  const contracts = new Map()
  for (const [, type, slug] of source.matchAll(/^example : ([\s\S]*?) :=\s*@?(\w+)$/gm)) {
    contracts.set(slug, type.replace(/\s+/g, ' '))
  }
  assert.equal(contracts.size, 25)
  for (const {slug, statement} of analysisTheorems) {
    assert.equal(statement.replace(/\s+/g, ' '), contracts.get(slug), slug)
  }
})

test('the displayed conclusion preserves quantifiers, equivalences and strict indexing', () => {
  const byName = new Map(analysisTheorems.map(topic => [topic.slug, topic]))
  const result = slug => byName.get(slug).result ?? byName.get(slug).short
  assert.match(result('tendstoIff'), /⇔[\s\S]*∀ ε > 0, ∃ N, ∀ n ≥ N/)
  assert.match(result('commonTail'), /∃ N, ∀ n ≥ N,[\s\S]*\|uₙ − a\| < ε\/2[\s\S]*\|vₙ − b\| < ε\/2/)
  for (const slug of ['boundedOfTail', 'boundedOfLimit']) assert.match(result(slug), /∃ B, ∀ n, \|uₙ\| ≤ B/)
  assert.match(result('monotoneConvergesIff'), /∃ a,[\s\S]*⇔[\s\S]*∃ B, ∀ n, uₙ ≤ B/)
  for (const slug of ['monotoneSubsequence', 'bolzanoWeierstrass']) {
    assert.match(result(slug), /strictly increasing φ : ℕ → ℕ/)
  }
  assert.match(result('bolzanoWeierstrass'), /∃ a ∈ ℝ/)
})
