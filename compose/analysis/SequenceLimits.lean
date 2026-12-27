import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Real Analysis I · Limits of sequences

What does it mean for 3 + 1/(n+1) to approach 3, and why can it have no other limit?
Start with the ε–N definition. Prove the addition law and uniqueness directly from
that definition, then express the answer in Mathlib’s notation.
-/

namespace RealAnalysisI
open Filter Topology

/-- Every positive tolerance holds for all terms from some index onward. -/
def ConvergesTo (u : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, |u n - a| < ε

variable {u v : ℕ → ℝ} {a b ε : ℝ}

/-- On the real line, distance is the absolute value of a difference. -/
theorem tendstoIff : Tendsto u atTop (𝓝 a) ↔ ConvergesTo u a := by
  simp only [Metric.tendsto_atTop, Real.dist_eq, ConvergesTo]

/-- A constant sequence already meets every tolerance at index zero. -/
theorem constantLimit (c : ℝ) : ConvergesTo (fun _ => c) c := by
  intro δ hδ
  refine ⟨0, ?_⟩
  intro n _
  simpa only [sub_self, abs_zero] using hδ

/-- Two errors each below ε/2 have sum below ε. -/
theorem halfBound {x y : ℝ} (hx : x < ε / 2) (hy : y < ε / 2) : x + y < ε := by
  calc
    x + y < ε / 2 + ε / 2 := add_lt_add hx hy
    _ = ε := add_halves ε

/-- Take the later of the two starting indices to control both errors at once. -/
theorem commonTail (hu : ConvergesTo u a) (hv : ConvergesTo v b) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, |u n - a| < ε / 2 ∧ |v n - b| < ε / 2 := by
  obtain ⟨i, hi⟩ := hu (ε / 2) (half_pos hε)
  obtain ⟨j, hj⟩ := hv (ε / 2) (half_pos hε)
  refine ⟨max i j, ?_⟩
  intro n hn
  exact ⟨hi n ((le_max_left i j).trans hn), hj n ((le_max_right i j).trans hn)⟩

/-- The triangle inequality bounds the error of a sum by the two separate errors. -/
theorem addLimit (hu : ConvergesTo u a) (hv : ConvergesTo v b) :
    ConvergesTo (fun n => u n + v n) (a + b) := by
  intro δ hδ
  obtain ⟨N, hN⟩ := commonTail hu hv hδ
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨hx, hy⟩ := hN n hn
  calc
    |u n + v n - (a + b)| = |(u n - a) + (v n - b)| := by rw [add_sub_add_comm]
    _ ≤ |u n - a| + |v n - b| := abs_add_le _ _
    _ < δ := halfBound hx hy

/-- Adding the same constant to every term shifts the limit by that constant. -/
theorem shiftLimit (c : ℝ) (hu : ConvergesTo u a) :
    ConvergesTo (fun n => c + u n) (c + a) :=
  addLimit (constantLimit c) hu

/-- If two limits differ by d > 0, a late term would be less than d/2 from both.
The triangle inequality then gives d ≤ the sum of these distances < d. -/
theorem uniqueLimit (ha : ConvergesTo u a) (hb : ConvergesTo u b) : a = b := by
  by_contra h
  have hgap : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr h)
  obtain ⟨N, hN⟩ := commonTail ha hb hgap
  obtain ⟨hx, hy⟩ := hN N le_rfl
  apply (lt_irrefl |a - b|)
  calc
    |a - b| ≤ |a - u N| + |u N - b| := abs_sub_le _ _ _
    _ = |u N - a| + |u N - b| := by rw [abs_sub_comm a (u N)]
    _ < |a - b| := halfBound hx hy

/-- Choose a natural number larger than 1/ε. Every later denominator is even larger. -/
theorem reciprocalLimit : ConvergesTo (fun n => 1 / ((n : ℝ) + 1)) 0 := by
  intro δ hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨N, ?_⟩
  intro n hn
  have hpos : 0 < (n : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one
  rw [sub_zero, abs_of_pos (one_div_pos.mpr hpos)]
  exact (one_div_lt hpos hδ).mpr (lt_of_lt_of_le hN ((Nat.cast_le.mpr hn).trans (lt_add_one _).le))

/-- The reciprocal tends to zero, so adding three makes the limit three. -/
theorem shiftedReciprocalLimit :
    ConvergesTo (fun n => 3 + 1 / ((n : ℝ) + 1)) 3 := by
  simpa only [add_zero] using shiftLimit 3 reciprocalLimit

/-- The example has exactly one limit, stated with Mathlib’s standard filter. -/
theorem shiftedReciprocalIff (x : ℝ) :
    Tendsto (fun n : ℕ => 3 + 1 / ((n : ℝ) + 1)) atTop (𝓝 x) ↔ x = 3 := by
  rw [tendstoIff]
  constructor
  · intro hx
    exact uniqueLimit hx shiftedReciprocalLimit
  · intro hx
    rw [hx]
    exact shiftedReciprocalLimit

#print axioms ConvergesTo
#print axioms tendstoIff
#print axioms constantLimit
#print axioms halfBound
#print axioms commonTail
#print axioms addLimit
#print axioms shiftLimit
#print axioms uniqueLimit
#print axioms reciprocalLimit
#print axioms shiftedReciprocalLimit
#print axioms shiftedReciprocalIff

end RealAnalysisI
