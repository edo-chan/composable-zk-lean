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

namespace RealAnalysisI
open Filter Topology

variable {u v w : ℕ → ℝ} {a b : ℝ}

/-- A tail in the unit ball about a fixed point leaves only finitely many
earlier terms. Take the larger of a bound for their magnitudes and the tail bound. -/
theorem boundedOfTail {N : ℕ} (h : ∀ n ≥ N, |u n - a| < 1) :
    ∃ B : ℝ, ∀ n, |u n| ≤ B := by
  obtain ⟨M, hM⟩ := (Set.finite_range (fun i : Fin N => |u i.val|)).bddAbove
  refine ⟨max M (1 + |a|), ?_⟩
  intro n
  rcases lt_or_ge n N with hn | hn
  · exact (hM (Set.mem_range_self (⟨n, hn⟩ : Fin N))).trans (le_max_left _ _)
  · have hdiff := (abs_sub_abs_le_abs_sub (u n) a).trans (h n hn).le
    exact (sub_le_iff_le_add.mp hdiff).trans (le_max_right _ _)

/-- Use tolerance one to put the tail in a fixed ball around the limit. -/
theorem boundedOfLimit (hu : ConvergesTo u a) : ∃ B : ℝ, ∀ n, |u n| ≤ B := by
  obtain ⟨N, hN⟩ := hu 1 zero_lt_one
  exact boundedOfTail hN

/-- If the limits reversed an eventual inequality, two errors smaller than
half their gap could never account for the reversal at a shared late index. -/
theorem limitComparison (hu : ConvergesTo u a) (hv : ConvergesTo v b)
    (h : ∃ k, ∀ n ≥ k, u n ≤ v n) : a ≤ b := by
  by_contra! hba
  obtain ⟨k, hk⟩ := h
  obtain ⟨N, hN⟩ := commonTail hu hv (sub_pos.mpr hba)
  let n := max k N
  obtain ⟨hx, hy⟩ := hN n (le_max_right _ _)
  apply lt_irrefl (a - b)
  calc
    a - b = a - u n + (u n - b) := (sub_add_sub_cancel _ _ _).symm
    _ ≤ a - u n + (v n - b) := add_le_add_left (sub_le_sub_right (hk n (le_max_left _ _)) b) _
    _ < a - b := halfBound (abs_sub_lt_iff.mp hx).2 (abs_sub_lt_iff.mp hy).1

/-- Once both outer sequences lie in the tolerance interval, the middle
sequence inherits its upper and lower inequalities, one from each side. -/
theorem squeezeLimit (hu : ConvergesTo u a) (hw : ConvergesTo w a)
    (h : ∃ k, ∀ n ≥ k, u n ≤ v n ∧ v n ≤ w n) : ConvergesTo v a := by
  intro ε hε
  obtain ⟨k, hk⟩ := h
  obtain ⟨i, hi⟩ := hu ε hε
  obtain ⟨j, hj⟩ := hw ε hε
  refine ⟨max k (max i j), ?_⟩
  intro n hn
  obtain ⟨hkn, hij⟩ := max_le_iff.mp hn
  obtain ⟨hin, hjn⟩ := max_le_iff.mp hij
  obtain ⟨hl, hr⟩ := hk n hkn
  exact abs_sub_lt_iff.mpr
    ⟨(sub_le_sub_right hr a).trans_lt (abs_sub_lt_iff.mp (hj n hjn)).1,
     (sub_le_sub_left hl a).trans_lt (abs_sub_lt_iff.mp (hi n hin)).2⟩

/-- Strictly increasing natural indices satisfy n ≤ φ n, so the original
starting index works for every subsequence. -/
theorem subsequenceLimit (hu : ConvergesTo u a) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ConvergesTo (u ∘ φ) a := by
  intro ε hε
  obtain ⟨N, hN⟩ := hu ε hε
  exact ⟨N, fun n hn => hN (φ n) (hn.trans (hφ.id_le n))⟩

/-- The remainder upon division by two is nonnegative and smaller than two,
so its magnitude is at most one at every index. -/
theorem alternatingBounded (n : ℕ) : |((n % 2 : ℕ) : ℝ)| ≤ 1 := by
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le_one.mpr (Nat.le_of_lt_succ (Nat.mod_lt n (by decide)))

/-- The bounded sequence 0, 1, 0, 1, … has constant even and odd
subsequences. A limit of the whole sequence would have to equal both constants. -/
theorem alternatingDiverges :
    ¬ ∃ a, ConvergesTo (fun n => ((n % 2 : ℕ) : ℝ)) a := by
  rintro ⟨a, ha⟩
  have he : StrictMono (fun n : ℕ => 2 * n) :=
    fun _ _ h => Nat.mul_lt_mul_of_pos_left h (by decide)
  have ho : StrictMono (fun n : ℕ => 2 * n + 1) :=
    fun _ _ h => Nat.add_lt_add_right (he h) 1
  have hzero : ConvergesTo (fun _ => 0) a := by
    simpa only [Function.comp_def, Nat.mul_mod_right, Nat.cast_zero] using subsequenceLimit ha he
  have hone : ConvergesTo (fun _ => 1) a := by
    simpa [Function.comp_def, Nat.add_mod] using subsequenceLimit ha ho
  exact zero_ne_one ((uniqueLimit (constantLimit 0) hzero).trans (uniqueLimit hone (constantLimit 1)))

/-- The supremum bounds every term. Some term exceeds the supremum minus ε,
and monotonicity keeps all later terms above that threshold. -/
theorem monotoneLimit (hm : Monotone u) (hb : BddAbove (Set.range u)) :
    ConvergesTo u (sSup (Set.range u)) := by
  intro ε hε
  obtain ⟨_, ⟨N, rfl⟩, hN⟩ :=
    exists_lt_of_lt_csSup (Set.range_nonempty u) (sub_lt_self _ hε)
  refine ⟨N, ?_⟩
  intro n hn
  have hup := le_csSup hb (Set.mem_range_self n)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hup)]
  exact sub_lt_comm.mp (hN.trans_le (hm hn))

/-- For a nondecreasing sequence the necessary bound on all magnitudes
provides the upper bound that suffices for convergence to the supremum. -/
theorem monotoneConvergesIff (hm : Monotone u) :
    (∃ a, ConvergesTo u a) ↔ BddAbove (Set.range u) := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨B, hB⟩ := boundedOfLimit ha
    refine ⟨B, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (le_abs_self _).trans (hB n)
  · exact fun hb => ⟨_, monotoneLimit hm hb⟩

/-- The Cauchy condition compares every pair of sufficiently late terms
without choosing a prospective limit. -/
def CauchySequence (u : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, |u m - u n| < ε

/-- Two terms each within ε/2 of the limit are within ε of each other. -/
theorem cauchyOfLimit (hu : ConvergesTo u a) : CauchySequence u := by
  intro ε hε
  obtain ⟨N, hN⟩ := hu (ε / 2) (half_pos hε)
  refine ⟨N, ?_⟩
  intro m hm n hn
  have hr := hN n hn
  rw [abs_sub_comm] at hr
  exact (abs_sub_le (u m) a (u n)).trans_lt (halfBound (hN m hm) hr)

/-- The infima of the tails increase and stay bounded above. Their limit
also attracts the original sequence because the Cauchy condition makes the
gap between each late term and the infimum of its own tail arbitrarily small. -/
theorem limitOfCauchy (hc : CauchySequence u) : ∃ a, ConvergesTo u a := by
  obtain ⟨K, hK⟩ := hc 1 zero_lt_one
  obtain ⟨B, hB⟩ :=
    boundedOfTail (u := u) (a := u K) (N := K) (fun n hn => hK n hn K le_rfl)
  let tail (n : ℕ) : Set ℝ := {x | ∃ m ≥ n, u m = x}
  let lower (n : ℕ) := sInf (tail n)
  have hmem (n : ℕ) : u n ∈ tail n := ⟨n, le_rfl, rfl⟩
  have hbelow (n : ℕ) : BddBelow (tail n) := by
    refine ⟨-B, ?_⟩
    rintro _ ⟨m, _, rfl⟩
    exact (abs_le.mp (hB m)).1
  have hle (n : ℕ) : lower n ≤ u n := csInf_le (hbelow n) (hmem n)
  have hmono : Monotone lower := by
    intro i j hij
    apply le_csInf ⟨_, hmem j⟩
    rintro _ ⟨m, hm, rfl⟩
    exact csInf_le (hbelow i) ⟨m, hij.trans hm, rfl⟩
  have habove : BddAbove (Set.range lower) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hle n).trans (abs_le.mp (hB n)).2
  obtain ⟨a, hlim⟩ := (monotoneConvergesIff hmono).mpr habove
  refine ⟨a, ?_⟩
  intro ε hε
  obtain ⟨i, hi⟩ := hc (ε / 2) (half_pos hε)
  obtain ⟨j, hj⟩ := hlim (ε / 2) (half_pos hε)
  refine ⟨max i j, ?_⟩
  intro n hn
  obtain ⟨hin, hjn⟩ := max_le_iff.mp hn
  have hgap : u n - ε / 2 ≤ lower n := by
    apply le_csInf ⟨_, hmem n⟩
    rintro _ ⟨m, hm, rfl⟩
    exact sub_le_comm.mp (abs_sub_lt_iff.mp (hi n hin m (hin.trans hm))).1.le
  calc
    |u n - a| ≤ |u n - lower n| + |lower n - a| := abs_sub_le _ _ _
    _ = u n - lower n + |lower n - a| := by rw [abs_of_nonneg (sub_nonneg.mpr (hle n))]
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt (sub_le_comm.mp hgap) (hj n hjn)
    _ = ε := add_halves ε

#print axioms boundedOfTail
#print axioms boundedOfLimit
#print axioms limitComparison
#print axioms squeezeLimit
#print axioms subsequenceLimit
#print axioms alternatingBounded
#print axioms alternatingDiverges
#print axioms monotoneLimit
#print axioms monotoneConvergesIff
#print axioms CauchySequence
#print axioms cauchyOfLimit
#print axioms limitOfCauchy

end RealAnalysisI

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

namespace RealAnalysisI
open Filter Topology

/-- If every tail has a term outside a fixed open ε-ball about a, the sequence
cannot converge to a. The sequence may still converge to a different limit. -/
theorem notTendstoOfFrequentError {u : ℕ → ℝ} {a ε : ℝ} (hε : 0 < ε)
    (h : ∀ N : ℕ, ∃ n ≥ N, ¬ |u n - a| < ε) : ¬ Tendsto u atTop (𝓝 a) := by
  intro hu
  obtain ⟨N, hN⟩ := tendstoIff.mp hu ε hε
  obtain ⟨n, hn, he⟩ := h N
  exact he (hN n hn)

#print axioms notTendstoOfFrequentError

end RealAnalysisI

-- Appended to the reviewed course by replay.sh. Keep the lesson module name stable.
namespace CourseReplay
open Lean Elab Command

-- Version 1. Unsigned LEB128 integers, byte-counted UTF-8 strings, typed name
-- components. Expression nodes are emitted in postorder with zero-based child
-- indices, so sharing is independent of allocation order. The last node is the root.
partial def nat (n : Nat) : ByteArray :=
  if n < 128 then ⟨#[n.toUInt8]⟩ else ⟨#[(128 + n % 128).toUInt8]⟩ ++ nat (n / 128)

def string (s : String) : ByteArray := nat s.utf8ByteSize ++ s.toUTF8

def name : Name → ByteArray
  | .anonymous => nat 0
  | .str p s => nat 1 ++ name p ++ string s
  | .num p i => nat 2 ++ name p ++ nat i

def level : Level → Except String ByteArray
  | .zero => pure (nat 0)
  | .succ u => do return nat 1 ++ (← level u)
  | .max u v => do return nat 2 ++ (← level u) ++ (← level v)
  | .imax u v => do return nat 3 ++ (← level u) ++ (← level v)
  | .param n => pure (nat 4 ++ name n)
  | .mvar _ => throw "unresolved universe"

def binder : BinderInfo → ByteArray
  | .default => nat 0
  | .implicit => nat 1
  | .strictImplicit => nat 2
  | .instImplicit => nat 3

def metadata (m : MData) : Except String ByteArray := do
  let mut bytes := nat m.entries.length
  for (k, v) in m.entries do
    bytes := bytes ++ name k
    match v with
    | .ofString s => bytes := bytes ++ nat 0 ++ string s
    | .ofBool b => bytes := bytes ++ nat 1 ++ nat b.toNat
    | .ofName n => bytes := bytes ++ nat 2 ++ name n
    | .ofNat n => bytes := bytes ++ nat 3 ++ nat n
    | .ofInt i => bytes := bytes ++ nat 4 ++ string (toString i)
    | .ofSyntax _ => throw "unsupported syntax metadata"
  return bytes

structure Encoding where
  ids : Std.HashMap ExprStructEq Nat := {}
  bytes : ByteArray := "Lean.Expr/1".toUTF8

partial def encode (e : Expr) : StateT Encoding (Except String) ByteArray := do
  if let some i := (← get).ids[ExprStructEq.mk e]? then return nat i
  let node ← match e with
    | .bvar i => pure (nat 0 ++ nat i)
    | .sort u => do pure (nat 1 ++ (← level u))
    | .const n us => do
      let mut bytes := nat 2 ++ name n ++ nat us.length
      for u in us do bytes := bytes ++ (← level u)
      pure bytes
    | .app f a => do pure (nat 3 ++ (← encode f) ++ (← encode a))
    | .lam n t b bi => do pure (nat 4 ++ name n ++ binder bi ++ (← encode t) ++ (← encode b))
    | .forallE n t b bi => do pure (nat 5 ++ name n ++ binder bi ++ (← encode t) ++ (← encode b))
    | .letE n t v b nd => do
      pure (nat 6 ++ name n ++ nat nd.toNat ++ (← encode t) ++ (← encode v) ++ (← encode b))
    | .lit (.natVal n) => pure (nat 7 ++ nat n)
    | .lit (.strVal s) => pure (nat 8 ++ string s)
    | .mdata m b => do pure (nat 9 ++ (← metadata m) ++ (← encode b))
    | .proj n i b => do pure (nat 10 ++ name n ++ nat i ++ (← encode b))
    | .fvar _ | .mvar _ => throw "open expression"
  let i := (← get).ids.size
  modify fun s => { ids := s.ids.insert ⟨e⟩ i, bytes := s.bytes ++ node }
  return nat i

def writeExpr (path : System.FilePath) (e : Expr) : CommandElabM Unit := do
  match (encode e).run {} with
  | .error msg => throwError "{path}: {msg}"
  | .ok (_, s) => IO.FS.writeBinFile path s.bytes

def abstractParents (th : TheoremVal) (parents : Array TheoremVal) : TheoremVal := Id.run do
  let mut body := th.value
  let mut ty := th.type
  for p in parents.reverse do
    let fv := mkFVar ⟨p.name⟩
    body := body.replace fun e => if e.isConstOf p.name then some fv else none
    body := mkLambda p.name .default p.type (body.abstract #[fv])
    ty := mkForall p.name .default p.type ty
  return { th with type := ty, value := body }

-- Only copy trusted, already imported constants and the two independently
-- checked predicates. Never insert a course theorem into a replay environment.
open private Lean.Kernel.Environment.add from Lean.Environment

def allowedAxioms := [``propext, ``Classical.choice, ``Quot.sound]

def slice (base : Environment) (th : TheoremVal) : CommandElabM (Array ConstantInfo) := do
  let mut minimal := (← mkEmptyEnvironment).toKernelEnv
  let mut used := #[]
  let mut needed := th.type.getUsedConstants ++ th.value.getUsedConstants
  let mut expanded := 0
  repeat
    for n in needed do
      if minimal.constants.contains n then continue
      let some c := base.find? n | throwError "not imported: {n}"
      if c.isUnsafe || c.isPartial || (n.getPrefix == `RealAnalysisI && c.isTheorem) then
        throwError "unexpected import: {n}"
      if let .axiomInfo _ := c then
        unless allowedAxioms.contains n do throwError "unapproved imported axiom {n}"
      used := used.push c
      minimal := Lean.Kernel.Environment.add minimal c
    match (Environment.ofKernelEnv minimal).addDeclCore 0 (.thmDecl th) none true with
    | .ok _ => return used
    | .error (.unknownConstant _ n) =>
      if minimal.constants.contains n then throwError "already loaded: {n}"
      needed := #[n]
    | .error ex =>
      -- A missing reduction can appear as a type mismatch rather than an
      -- unknown constant. Include the next layer of types and reducible bodies.
      if expanded == used.size then throwError "slice failure {th.name}: {ex.toMessageData (← getOptions)}"
      needed := #[]
      for c in used[expanded:] do
        needed := needed ++ c.type.getUsedConstants
        if let .defnInfo d := c then needed := needed ++ d.value.getUsedConstants
        if let .recInfo d := c then
          for r in d.rules do needed := needed.push r.ctor ++ r.rhs.getUsedConstants
        if let .inductInfo d := c then needed := needed ++ d.ctors.toArray
      expanded := used.size
  throwError "unexpected exit"

def names (ns : List Name) : ByteArray :=
  ns.foldl (fun b n => b ++ name n) (nat ns.length)

def declaration (c : ConstantInfo) : StateT Encoding (Except String) ByteArray := do
  let common := name c.name ++ names c.levelParams ++ (← encode c.type)
  match c with
  | .axiomInfo _ => return common ++ nat 0
  | .defnInfo d =>
    let hint := match d.hints with
      | .opaque => nat 0
      | .abbrev => nat 1
      | .regular h => nat 2 ++ nat h.toNat
    return common ++ nat 1 ++ (← encode d.value) ++ hint ++ names d.all
  | .thmInfo d => return common ++ nat 2 ++ (← encode d.value) ++ names d.all
  | .opaqueInfo d => return common ++ nat 3 ++ (← encode d.value) ++ names d.all
  | .quotInfo d =>
    let tag := match d.kind with
      | .type => 0
      | .ctor => 1
      | .lift => 2
      | .ind => 3
    return common ++ nat 4 ++ nat tag
  | .inductInfo d =>
    return common ++ nat 5 ++ nat d.numParams ++ nat d.numIndices ++ names d.all ++ names d.ctors
      ++ nat d.numNested ++ nat d.isRec.toNat ++ nat d.isReflexive.toNat
  | .ctorInfo d =>
    return common ++ nat 6 ++ name d.induct ++ nat d.cidx ++ nat d.numParams ++ nat d.numFields
  | .recInfo d =>
    let mut b := common ++ nat 7 ++ names d.all ++ nat d.numParams ++ nat d.numIndices
      ++ nat d.numMotives ++ nat d.numMinors ++ nat d.rules.length
    for r in d.rules do
      b := b ++ name r.ctor ++ nat r.nfields ++ (← encode r.rhs)
    return b ++ nat d.k.toNat

def writeSlice (path : System.FilePath) (cs : Array ConstantInfo) : CommandElabM Unit := do
  match (cs.mapM declaration).run {} with
  | .error msg => throwError "{path}: {msg}"
  | .ok (decls, s) =>
    let header := "Lean.Env/2".toUTF8 ++ nat s.bytes.size ++ s.bytes ++ nat decls.size
    let bytes := decls.foldl (· ++ ·) header
    IO.FS.writeBinFile path bytes
    IO.println s!"{path.fileName.getD ""} {cs.size} imports, {bytes.size} bytes"

set_option maxHeartbeats 200000000 in
run_cmd do
  let dir ← IO.getEnv "LEAN_REPLAY_OUT"
  let out := System.FilePath.mk (dir.getD ".")
  let env ← getEnv
  let some imported := env.importEnv? | throwError "missing imports"
  let mut base := imported
  let mut proofs : Array TheoremVal := #[]
  for line in (← getFileMap).source.splitOn "\n" do
    if !line.startsWith "theorem " then continue
    let n := Name.str `RealAnalysisI ((line.splitOn " ")[1]!)
    let some (.thmInfo th) := env.find? n | throwError "missing theorem {n}"
    proofs := proofs.push th
  let defs := [`RealAnalysisI.ConvergesTo, `RealAnalysisI.CauchySequence]
  for (n, info) in env.constants.map₂.toList do
    if n.getPrefix != `RealAnalysisI then continue
    let axs ← collectAxioms n
    unless axs.size == allowedAxioms.length && allowedAxioms.all axs.contains do
      throwError "unexpected axiom set for {n}: {axs}"
    if info.isUnsafe || info.isPartial || !info.levelParams.isEmpty || (base.find? n).isSome then
      throwError "invalid course declaration {n}"
    if defs.contains n then continue
    unless proofs.any (fun p => p.name == n) do throwError "unexpected declaration {n}"
  unless proofs.size == 26 && proofs[0]!.name == `RealAnalysisI.tendstoIff &&
      proofs[25]!.name == `RealAnalysisI.notTendstoOfFrequentError do
    throwError "expected 25 course theorems followed by the new consequence"
  for n in defs do
    let some (.defnInfo d) := env.find? n | throwError "missing definition {n}"
    let .ok checked := base.addDeclCore 0 (.defnDecl d) none true | throwError "invalid definition {n}"
    base := checked
    if dir.isSome then
      writeExpr (out / s!"{n.getString!}.type") d.type
      writeExpr (out / s!"{n.getString!}.term") d.value
  let mut seen : NameSet := {}
  let mut imports := #[]
  let mut graph := #[]
  let mut edges := 0
  for i in [:proofs.size] do
    let th := proofs[i]!
    let mut value := th.value
    -- Lean generates a private simp proof for tendstoIff. Check it against
    -- imports and the two definitions, then inline it instead of trusting it.
    for arg in th.value.getUsedConstants do
      if th.name.isPrefixOf arg && (base.find? arg).isNone then
        let some (.thmInfo aux) := env.find? arg | throwError "invalid helper {arg}"
        unless (base.addDeclCore 0 (.thmDecl aux) none true).isOk do throwError "invalid helper {arg}"
        value := value.replace fun e =>
          if e.isConstOf arg then some (aux.value.instantiateLevelParams aux.levelParams e.constLevels!) else none
    let th := { th with value }
    let direct := value.getUsedConstants
    let ids := (Array.range i).filter fun j => direct.contains proofs[j]!.name
    if i == 25 && (edges != 30 || ids != #[0]) then
      throwError "expected 30 course citations and only tendstoIff for the consequence"
    let parents := ids.map fun j => proofs[j]!
    let checked := abstractParents th parents
    let mut claim := checked.type
    let mut proof := checked.value
    for p in parents do
      let .forallE n ty rest .default := claim | throwError "missing type binder for {p.name}"
      let .lam m arg body .default := proof | throwError "missing proof binder for {p.name}"
      unless n == p.name && m == p.name && ty.equal p.type && arg.equal p.type do
        throwError "citation binder differs from {p.name}"
      claim := rest
      proof := body
    unless claim.equal th.type do throwError "wrong conclusion for {th.name}"
    unless (base.addDeclCore 0 (.thmDecl checked) none true).isOk do
      throwError "independent replay failed for {th.name}"
    let reapplied := { th with
      name := th.name ++ `reapplied
      value := mkAppN checked.value (parents.map fun p => mkConst p.name) }
    unless (env.addDeclCore 0 (.thmDecl reapplied) none true).isOk do
      throwError "original conclusion failed for {th.name}"
    for p in parents do
      let missing := abstractParents th (parents.filter fun q => q.name != p.name)
      let .error (.unknownConstant _ n) := base.addDeclCore 0 (.thmDecl missing) none true
        | throwError "expected missing premise {p.name} in {th.name}"
      unless n == p.name do throwError "unexpected missing constant {n}"
      let wrong := abstractParents th (parents.map fun q =>
        if q.name == p.name then { q with type := mkConst `False } else q)
      let .error (.declTypeMismatch ..) := base.addDeclCore 0 (.thmDecl { checked with type := wrong.type }) none true
        | throwError "expected type mismatch for {p.name} in {th.name}"
      edges := edges + 1
    if i == 0 || i == 25 then
      let stage := if i == 0 then 0 else 1
      let .ok (_, s) := (encode checked.value).run {} | throwError "cannot encode proof {th.name}"
      let len := s.bytes.size
      unless len > 0 && len ≤ 16384 do throwError "unsupported witness size for {th.name}"
      let header := ByteArray.mk #[len.toUInt8, (len / 256).toUInt8, 0, 0]
      IO.FS.writeBinFile (out / s!"term-{stage}.in") (header ++ s.bytes)
    if dir.isNone then continue
    let used ← slice base checked
    for c in used do
      if seen.contains c.name then continue
      seen := seen.insert c.name
      imports := imports.push c
    writeSlice (out / s!"{i}.env") used
    writeExpr (out / s!"{i}.term") checked.value
    writeExpr (out / s!"{i}.type") th.type
    writeExpr (out / s!"{i}.check") checked.type
    graph := graph.push (Json.mkObj [("name", toJson th.name.getString!), ("parents", toJson ids)])
  if dir.isNone then
    IO.println "Wrote term-0.in and term-1.in"
    return
  writeSlice (out / "union.env") imports
  IO.FS.writeFile (out / "graph.json") (Json.arr graph).compress
  IO.println s!"Checked {proofs.size} proofs, reapplied at original types. Rejected {edges} missing and {edges} mistyped premises."

end CourseReplay
