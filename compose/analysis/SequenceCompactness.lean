
namespace RealAnalysisI
open Filter Topology

/-- Call an index a peak if no later term is larger. Arbitrarily late peaks
give a nonincreasing subsequence. Beyond the last possible peak, each
chosen term has a strictly larger successor somewhere later. -/
theorem monotoneSubsequence (u : ℕ → ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (Monotone (u ∘ φ) ∨ Antitone (u ∘ φ)) := by
  let peak (i : ℕ) := ∀ j > i, u j ≤ u i
  by_cases hp : ∀ n, ∃ i > n, peak i
  · let nextPeak (n : ℕ) := Classical.choose (hp n)
    have hs (n : ℕ) : n < nextPeak n ∧ peak (nextPeak n) := Classical.choose_spec (hp n)
    let φ (n : ℕ) := nextPeak^[n + 1] 0
    have hstep (n : ℕ) : φ (n + 1) = nextPeak (φ n) := Function.iterate_succ_apply' _ _ _
    have hinc (n : ℕ) : φ n < φ (n + 1) := by
      rw [hstep]
      exact (hs (φ n)).1
    refine ⟨φ, strictMono_nat_of_lt_succ hinc, Or.inr ?_⟩
    apply antitone_nat_of_succ_le
    intro n
    have hpeak : peak (φ n) := by
      unfold φ
      rw [Function.iterate_succ_apply']
      exact (hs _).2
    exact hpeak _ (hinc n)
  · push_neg at hp
    obtain ⟨K, hK⟩ := hp
    have hlater (i : {i : ℕ // K < i}) :
        ∃ j : {j : ℕ // K < j}, i.val < j.val ∧ u i.val < u j.val := by
      have hn : ¬ peak i.val := hK i.val i.property
      unfold peak at hn
      push_neg at hn
      obtain ⟨j, hij, hu⟩ := hn
      exact ⟨⟨j, i.property.trans hij⟩, hij, hu⟩
    let jump := fun i => Classical.choose (hlater i)
    let index (n : ℕ) := jump^[n] ⟨K + 1, Nat.lt_succ_self K⟩
    let φ (n : ℕ) := (index n).val
    have hs (n : ℕ) : φ n < φ (n + 1) ∧ u (φ n) < u (φ (n + 1)) := by
      have hstep : index (n + 1) = jump (index n) := Function.iterate_succ_apply' _ _ _
      unfold φ
      rw [hstep]
      exact Classical.choose_spec (hlater (index n))
    exact ⟨φ, strictMono_nat_of_lt_succ (fun n => (hs n).1),
      Or.inl (monotone_nat_of_le_succ (fun n => (hs n).2.le))⟩

/-- Extract a monotone subsequence and use its inherited bound. In the
nonincreasing case negation gives a nondecreasing sequence, and reversing
the sign of its limit preserves every absolute error. -/
theorem bolzanoWeierstrass {u : ℕ → ℝ} (hb : ∃ B : ℝ, ∀ n, |u n| ≤ B) :
    ∃ (φ : ℕ → ℕ) (a : ℝ), StrictMono φ ∧ ConvergesTo (u ∘ φ) a := by
  obtain ⟨B, hB⟩ := hb
  obtain ⟨φ, hφ, hm | hm⟩ := monotoneSubsequence u
  · have hup : BddAbove (Set.range (u ∘ φ)) := by
      refine ⟨B, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact (le_abs_self _).trans (hB (φ n))
    exact ⟨φ, _, hφ, monotoneLimit hm hup⟩
  · let v (n : ℕ) := -u (φ n)
    have hv : Monotone v := fun _ _ hij => neg_le_neg (hm hij)
    have hup : BddAbove (Set.range v) := by
      refine ⟨B, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact (neg_le_abs _).trans (hB (φ n))
    obtain ⟨a, ha⟩ := (monotoneConvergesIff hv).mpr hup
    refine ⟨φ, -a, hφ, ?_⟩
    intro ε hε
    obtain ⟨N, hN⟩ := ha ε hε
    refine ⟨N, ?_⟩
    intro n hn
    calc
      |(u ∘ φ) n - -a| = |-v n - -a| := by rw [show -v n = (u ∘ φ) n from neg_neg _]
      _ = |v n - a| := by rw [neg_sub_neg, abs_sub_comm]
      _ < ε := hN n hn

/-- Exercise. Does dividing the divergent sequence 0, 1, 0, 1, … by n + 1
restore convergence? Squeeze the quotient between zero and 1/(n + 1). -/
theorem dampedAlternationLimit :
    ConvergesTo (fun n => ((n % 2 : ℕ) : ℝ) / ((n : ℝ) + 1)) 0 := by
  apply squeezeLimit (constantLimit 0) reciprocalLimit
  refine ⟨0, ?_⟩
  intro n _
  have hden : 0 ≤ (n : ℝ) + 1 := add_nonneg (Nat.cast_nonneg n) zero_le_one
  have hnum := (le_abs_self _).trans (alternatingBounded n)
  exact ⟨div_nonneg (Nat.cast_nonneg _) hden, div_le_div_of_nonneg_right hnum hden⟩

/-- Exercise. Find a convergent subsequence of 0, 1, 0, 1, … without
changing its terms. The indices 2n + 1 increase strictly and select only ones. -/
theorem alternatingOddLimit :
    StrictMono (fun n : ℕ => 2 * n + 1) ∧
      ConvergesTo (fun n => (((2 * n + 1) % 2 : ℕ) : ℝ)) 1 := by
  constructor
  · intro i j hij
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hij (by decide)) 1
  · simpa [Nat.add_mod] using constantLimit 1

#print axioms monotoneSubsequence
#print axioms bolzanoWeierstrass
#print axioms dampedAlternationLimit
#print axioms alternatingOddLimit

end RealAnalysisI
