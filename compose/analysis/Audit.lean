/- Append after all lessons. Check even private helpers and unused declarations.
   Lean checks proof validity. Reviewing the pinned source checks how it was proved. -/
open Lean in
run_cmd do
  (← getEnv).constants.map₂.forM fun name info => do
    if info.isUnsafe then
      throwError "Unsafe declaration {name}"
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

/- State the contracts independently. Use @ to check all hypotheses, including
   implicit arguments, and rfl to fix the meaning of the local predicates. -/
section
open RealAnalysisI Filter Topology

example (u : ℕ → ℝ) (a : ℝ) : ConvergesTo u a =
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, |u n - a| < ε) := rfl

example : ∀ (u : ℕ → ℝ) (a : ℝ), Tendsto u atTop (𝓝 a) ↔ ConvergesTo u a := @tendstoIff
example : ∀ c : ℝ, ConvergesTo (fun _ => c) c := @constantLimit
example : ∀ ε x y : ℝ, x < ε / 2 → y < ε / 2 → x + y < ε := @halfBound
example : ∀ (u v : ℕ → ℝ) (a b ε : ℝ), ConvergesTo u a → ConvergesTo v b → 0 < ε →
    ∃ N : ℕ, ∀ n ≥ N, |u n - a| < ε / 2 ∧ |v n - b| < ε / 2 := @commonTail
example : ∀ (u v : ℕ → ℝ) (a b : ℝ), ConvergesTo u a → ConvergesTo v b →
    ConvergesTo (fun n => u n + v n) (a + b) := @addLimit
example : ∀ (u : ℕ → ℝ) (a c : ℝ), ConvergesTo u a →
    ConvergesTo (fun n => c + u n) (c + a) := @shiftLimit
example : ∀ (u : ℕ → ℝ) (a b : ℝ), ConvergesTo u a → ConvergesTo u b → a = b := @uniqueLimit
example : ConvergesTo (fun n => 1 / ((n : ℝ) + 1)) 0 := reciprocalLimit
example : ConvergesTo (fun n => 3 + 1 / ((n : ℝ) + 1)) 3 := shiftedReciprocalLimit
example : ∀ x : ℝ, Tendsto (fun n : ℕ => 3 + 1 / ((n : ℝ) + 1)) atTop (𝓝 x) ↔ x = 3 :=
  @shiftedReciprocalIff

example : ∀ (u : ℕ → ℝ) (a : ℝ) (N : ℕ), (∀ n ≥ N, |u n - a| < 1) →
    ∃ B : ℝ, ∀ n, |u n| ≤ B := @boundedOfTail
example : ∀ (u : ℕ → ℝ) (a : ℝ), ConvergesTo u a → ∃ B : ℝ, ∀ n, |u n| ≤ B := @boundedOfLimit
example : ∀ (u v : ℕ → ℝ) (a b : ℝ), ConvergesTo u a → ConvergesTo v b →
    (∃ k, ∀ n ≥ k, u n ≤ v n) → a ≤ b := @limitComparison
example : ∀ (u v w : ℕ → ℝ) (a : ℝ), ConvergesTo u a → ConvergesTo w a →
    (∃ k, ∀ n ≥ k, u n ≤ v n ∧ v n ≤ w n) → ConvergesTo v a := @squeezeLimit
example : ∀ (u : ℕ → ℝ) (a : ℝ), ConvergesTo u a → ∀ φ : ℕ → ℕ, StrictMono φ →
    ConvergesTo (u ∘ φ) a := @subsequenceLimit
example : ∀ n : ℕ, |((n % 2 : ℕ) : ℝ)| ≤ 1 := @alternatingBounded
example : ¬ ∃ a, ConvergesTo (fun n => ((n % 2 : ℕ) : ℝ)) a := alternatingDiverges
example : ∀ u : ℕ → ℝ, Monotone u → BddAbove (Set.range u) →
    ConvergesTo u (sSup (Set.range u)) := @monotoneLimit
example : ∀ u : ℕ → ℝ, Monotone u → ((∃ a, ConvergesTo u a) ↔ BddAbove (Set.range u)) :=
  @monotoneConvergesIff

example (u : ℕ → ℝ) : CauchySequence u =
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, |u m - u n| < ε) := rfl
example : ∀ (u : ℕ → ℝ) (a : ℝ), ConvergesTo u a → CauchySequence u := @cauchyOfLimit
example : ∀ u : ℕ → ℝ, CauchySequence u → ∃ a, ConvergesTo u a := @limitOfCauchy

example : ∀ u : ℕ → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ (Monotone (u ∘ φ) ∨ Antitone (u ∘ φ)) :=
  @monotoneSubsequence
example : ∀ u : ℕ → ℝ, (∃ B : ℝ, ∀ n, |u n| ≤ B) →
    ∃ (φ : ℕ → ℕ) (a : ℝ), StrictMono φ ∧ ConvergesTo (u ∘ φ) a := @bolzanoWeierstrass
example : ConvergesTo (fun n => ((n % 2 : ℕ) : ℝ) / ((n : ℝ) + 1)) 0 := dampedAlternationLimit
example : StrictMono (fun n : ℕ => 2 * n + 1) ∧
    ConvergesTo ((fun n : ℕ => ((n % 2 : ℕ) : ℝ)) ∘ (fun n => 2 * n + 1)) 1 :=
  alternatingOddLimit

end
