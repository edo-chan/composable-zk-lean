/- Desktop export for Lemma graph certificates.
   From a prepared Mathlib checkout at c44e0c8ee63ca166450922a373c7409c5d26b00b
   with Lean 4.19.0, run this command, choosing a new private output directory:

   LEMMA_OUTPUT="$HOME/lemma-terms" lake env lean --root="$HOME/my-proof" "$HOME/my-proof/Sequences.lean"

   Save this file as Sequences.lean directly in the --root directory.
   Keep it and your output directory outside any publicly served folder.

   Prefix with LEMMA_STAGE=5 to export only shiftLimit, for example. Change
   only the proof body. Keep the same statement and cite every listed parent.
   A different proof may use only imports present in that guest. Each term-N.in
   contains your proof, so keep it private. Select it locally in the browser.
   This file does not issue certificates or contact a server.
-/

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

def fromDotted (s : String) : Name :=
  (s.splitOn ".").foldl (fun p part =>
    match part.toNat? with
    | some i => Name.num p i
    | none => Name.str p part) .anonymous

def stages : Array (Nat × Name × Array Name × String × String) := #[
  (0, `RealAnalysisI.tendstoIff, #[], "4c65616e2e457870722f31020100034e617400020100045265616c00050201010101000161025f400953657175656e636573045f6879676a0000010201000349666600020101000646696c7465720754656e6473746f0200000304000305010001030607020101000646696c746572056174546f70010003090002010100034e61740c696e73745072656f7264657200030a0b03080c020100046e6864730100030e01020101000c556e69666f726d537061636512746f546f706f6c6f676963616c53706163650100031001020101001150736575646f4d657472696353706163650e746f556e69666f726d5370616365010003120102010100045265616c1170736575646f4d6574726963537061636500031314031115030f160000031718030d1903031a020101000d5265616c416e616c79736973490b436f6e766572676573546f00031c07031d18031b1e050100016101011f0501000175010220", "Nat\nReal\nIff\nFilter.Tendsto\nFilter.atTop\nNat.instPreorder\nnhds\nUniformSpace.toTopologicalSpace\nPseudoMetricSpace.toUniformSpace\nReal.pseudoMetricSpace\nRealAnalysisI.ConvergesTo\nof_eq_true\nPartialOrder.toPreorder\nSemilatticeSup.toPartialOrder\nLattice.toSemilatticeSup\nDistribLattice.toLattice\ninstDistribLatticeNat\nLT.lt\nReal.instLT\nOfNat.ofNat\nZero.toOfNat0\nReal.instZero\nExists\nGE.ge\ninstLENat\nabs\nReal.lattice\nReal.instAddGroup\nHSub.hSub\ninstHSub\nReal.instSub\nEq.trans\nGT.gt\nPreorder.toLE\nDist.dist\nPseudoMetricSpace.toDist\nTrue\ncongrArg\nPseudoMetricSpace\nNonempty\nSemilatticeSup\npropext\nMetric.tendsto_atTop\ninstNonemptyOfInhabited\ninstInhabitedNat\niff_self\noutParam\nEq\nLT.mk\n_private.Mathlib.Data.Real.Basic.0.Real.lt\nPseudoMetricSpace.mk\nDist.mk\nReal.wrapped._@.Mathlib.Data.Real.Basic._hyg.2311\nLE\ninferInstance\ninstDistribLatticeOfLinearOrder\nDistribLattice.mk\nLinearOrder.toLattice\nLattice.mk\nSemilatticeSup.mk\nLinearOrder.toPartialOrder\nNat.instLinearOrder\nLinearOrder.mk\nPartialOrder.mk\nPreorder.mk\nFilter\nPreorder"),
  (1, `RealAnalysisI.constantLimit, #[], "4c65616e2e457870722f31020100045265616c00020101000d5265616c416e616c79736973490b436f6e766572676573546f00020100034e6174000001040201010101000178025f400953657175656e636573045f687967b20100020303010400000305060501000163000007", "Real\nRealAnalysisI.ConvergesTo\nNat\nLT.lt\nReal.instLT\nOfNat.ofNat\nZero.toOfNat0\nReal.instZero\nExists.intro\nGE.ge\ninstLENat\nabs\nReal.lattice\nReal.instAddGroup\nHSub.hSub\ninstHSub\nReal.instSub\ninstOfNatNat\nEq.mpr\nNegZeroClass.toZero\nSubNegZeroMonoid.toNegZeroClass\nSubtractionMonoid.toSubNegZeroMonoid\nAddGroup.toSubtractionMonoid\nid\nEq\ncongrArg\nSubNegMonoid.toSub\nAddGroup.toSubNegMonoid\nEq.trans\nAddZeroClass.toZero\nAddMonoid.toAddZeroClass\nSubNegMonoid.toAddMonoid\nsub_self\nabs_zero\nIsOrderedAddMonoid.toAddLeftMono\nReal.instAddCommMonoid\nReal.partialOrder\nReal.instIsOrderedAddMonoid\noutParam\nAddLeftMono\nHAdd.hAdd\ninstHAdd\nHAdd.mk\nAdd.add\nAddZeroClass.toAdd\nAddZeroClass.mk\nAddSemigroup.toAdd\nAddMonoid.toAddSemigroup\nAddCommMonoid.toAddMonoid\ninferInstance\nNonUnitalNonAssocSemiring.toAddCommMonoid\nNonUnitalNonAssocCommSemiring.toNonUnitalNonAssocSemiring\nNonUnitalNonAssocCommRing.toNonUnitalNonAssocCommSemiring\nNonUnitalNonAssocCommSemiring.mk\nNonUnitalNonAssocSemiring.mk\nAddCommMonoid.mk\nAddCommGroup.toAddGroup\nNonUnitalNonAssocRing.toAddCommGroup\nNonUnitalNonAssocCommRing.toNonUnitalNonAssocRing\nNonUnitalCommRing.toNonUnitalNonAssocCommRing\nNonUnitalNonAssocCommRing.mk\nNonUnitalRing.toNonUnitalNonAssocRing\nNonUnitalCommRing.toNonUnitalRing\nCommRing.toNonUnitalCommRing\nNonUnitalCommRing.mk\nNonUnitalRing.mk\nNonUnitalNonAssocRing.mk\nAddCommGroup.mk\nAddGroup.mk\nSubNegMonoid.mk\nNonUnitalSemiring.toNonUnitalNonAssocSemiring\nSemiring.toNonUnitalSemiring\nRing.toSemiring\nCommRing.toRing\nReal.commRing\nCommRing.mk\nRing.mk\nSemiring.mk\nNonUnitalSemiring.mk\nAddMonoid.mk\nAddSemigroup.mk\nAdd.mk\nAddGroupWithOne.toAddGroup\nAddMonoidWithOne.toAddMonoid\nAddGroupWithOne.toAddMonoidWithOne\nRing.toAddGroupWithOne\nAddGroupWithOne.mk\nAddMonoidWithOne.mk\nReal.instRing\nLE.le\nPreorder.toLE\nPartialOrder.toPreorder\nPartialOrder.mk\nPreorder.mk\nLE.mk\nSemilatticeInf.toPartialOrder\nLattice.toSemilatticeInf\nSemilatticeInf.mk\nSemilatticeSup.toPartialOrder\nLattice.toSemilatticeSup\nDistribLattice.toLattice\nReal.instDistribLattice\nDistribLattice.mk\nLattice.mk\nSemilatticeSup.mk\nZero\nNegZeroClass.mk\nAddMonoid.toZero\nSubNegZeroMonoid.toSubNegMonoid\nSubNegZeroMonoid.mk\nSubtractionMonoid.toSubNegMonoid\nSubtractionMonoid.mk\nLT.mk\n_private.Mathlib.Data.Real.Basic.0.Real.lt\nHSub.mk\nSub.sub\nAddGroupWithOne.toSub\nRing.toSub\nSub.mk\nReal.instAdd\n_private.Mathlib.Data.Real.Basic.0.Real.add\n_private.Mathlib.Data.Real.Basic.0.Real.zero\nOfNat.mk\nReal.wrapped._@.Mathlib.Data.Real.Basic._hyg.355\nZero.zero\nZero.mk\nExists"),
  (2, `RealAnalysisI.halfBound, #[], "4c65616e2e457870722f31020100045265616c0002010100024c54026c74010003010002010100045265616c06696e73744c5400030203000103040502010100044844697604684469760300000003070003080003090002010008696e7374484469760100030b00020101000c446976496e764d6f6e6f696405746f4469760100030d0002010100045265616c10696e7374446976496e764d6f6e6f696400030e0f030c10030a11000203121302010100054f664e6174056f664e61740100031500070203161702010013696e73744f664e617441744c6561737454776f0100031900031a1702010100045265616c0b696e73744e61744361737400031b1c02010011696e73744e617441744c6561737454776f00020100034e61740003151f07000320210201000c696e73744f664e61744e617400032321032224031e25031d26031827031428030629000303122b032c2803062d020101000448416464046841646403000000032f0003300003310002010008696e737448416464010003330002010100045265616c07696e73744164640003343503323603372b0338130304390004033a3b050100026879002e3c050100026878002a3d050100017901003e050100017801003f05010002ceb5010040", "Real\nLT.lt\nReal.instLT\nHDiv.hDiv\ninstHDiv\nDivInvMonoid.toDiv\nReal.instDivInvMonoid\nOfNat.ofNat\ninstOfNatAtLeastTwo\nReal.instNatCast\ninstNatAtLeastTwo\nNat\ninstOfNatNat\nHAdd.hAdd\ninstHAdd\nReal.instAdd\nTrans.trans\nEq\ninstTransEq_1\nadd_lt_add\nReal.instPreorder\nIsLeftCancelAdd.addLeftStrictMono_of_addLeftMono\nIsCancelAdd.toIsLeftCancelAdd\nIsOrderedCancelAddMonoid.toIsCancelAdd\nReal.instAddCommMonoid\nReal.partialOrder\nReal.instIsOrderedCancelAddMonoid\nIsOrderedAddMonoid.toAddLeftMono\nReal.instIsOrderedAddMonoid\nIsRightCancelAdd.addRightStrictMono_of_addRightMono\nIsCancelAdd.toIsRightCancelAdd\ncovariant_swap_add_of_covariant_add\nLE.le\nPreorder.toLE\nPartialOrder.toPreorder\nReal.instAddCommSemigroup\nadd_halves\nSemifield.toDivisionSemiring\nField.toSemifield\nReal.field\nZeroLEOneClass.neZero.two\nAddGroupWithOne.toAddMonoidWithOne\nRing.toAddGroupWithOne\nReal.instRing\nReal.instZeroLEOneClass\nNeZero.charZero_one\nIsStrictOrderedRing.toCharZero\nRing.toSemiring\nReal.instIsStrictOrderedRing\noutParam\nNat.AtLeastTwo\nHAdd.mk\nAdd.add\ninstAddNat\nAdd.mk\nNat.add\nOfNat.mk\nIsCancelAdd\nAddZeroClass.toAdd\nAdd\nAddMonoid.toAddZeroClass\nAddZeroClass.mk\nAddSemigroup.toAdd\nAddMonoid.toAddSemigroup\nAddCommMonoid.toAddMonoid\ninferInstance\nNonUnitalNonAssocSemiring.toAddCommMonoid\nNonUnitalNonAssocCommSemiring.toNonUnitalNonAssocSemiring\nNonUnitalNonAssocCommRing.toNonUnitalNonAssocCommSemiring\nNonUnitalNonAssocCommSemiring.mk\nNonUnitalNonAssocSemiring.mk\nAddCommMonoid.mk\nSubNegMonoid.toAddMonoid\nAddGroup.toSubNegMonoid\nAddCommGroup.toAddGroup\nNonUnitalNonAssocRing.toAddCommGroup\nNonUnitalNonAssocCommRing.toNonUnitalNonAssocRing\nNonUnitalCommRing.toNonUnitalNonAssocCommRing\nNonUnitalNonAssocCommRing.mk\nNonUnitalRing.toNonUnitalNonAssocRing\nNonUnitalCommRing.toNonUnitalRing\nCommRing.toNonUnitalCommRing\nNonUnitalCommRing.mk\nNonUnitalRing.mk\nNonUnitalNonAssocRing.mk\nAddCommGroup.mk\nAddGroup.mk\nSubNegMonoid.mk\nNonUnitalSemiring.toNonUnitalNonAssocSemiring\nSemiring.toNonUnitalSemiring\nCommRing.toRing\nReal.commRing\nCommRing.mk\nRing.mk\nSemiring.mk\nNonUnitalSemiring.mk\nAddMonoid.mk\nAddSemigroup.mk\n_private.Mathlib.Data.Real.Basic.0.Real.add\nReal.wrapped._@.Mathlib.Data.Real.Basic._hyg.471\nSubtype\nSubtype.mk\nAddLeftMono\nAddLeftStrictMono\nPreorder.toLT\nPartialOrder.mk\nPreorder.mk\nLT.mk\nAddCommMagma.toAdd\nAddCommSemigroup.toAddCommMagma\nAddCommMagma.mk\nAddCommSemigroup.toAddSemigroup\nAddCommMonoid.toAddCommSemigroup\nAddCommSemigroup.mk\nCovariantClass\nAddRightMono\nAddRightStrictMono\nZeroLEOneClass\nReal.instZero\nZero\nZero.mk\nAddZeroClass.toZero\nAddMonoid.toZero\nAddMonoidWithOne.toAddMonoid\nAddGroupWithOne.mk\nAddMonoidWithOne.mk\n_private.Mathlib.Data.Real.Basic.0.Real.zero\nZero.toOfNat0\nReal.wrapped._@.Mathlib.Data.Real.Basic._hyg.355\nZero.zero\nReal.instOne\nOne\nOne.mk\nAddMonoidWithOne.toOne\nSemiring.toOne\n_private.Mathlib.Data.Real.Basic.0.Real.one\nOne.toOfNat1\nReal.wrapped._@.Mathlib.Data.Real.Basic._hyg.413\nOne.one\nReal.instLE\nLE\n_private.Mathlib.Data.Real.Basic.0.Real.le\nReal.wrapped._@.Mathlib.Data.Real.Basic._hyg.2713\nLE.mk\nIsStrictOrderedRing\nReal.semiring\nSemiring\nCommSemiring.toSemiring\nReal.instCommSemiring\nCommRing.toCommSemiring\nCommSemiring.mk\nCharZero\nAddCommMonoidWithOne.toAddMonoidWithOne\nAddMonoidWithOne\nNonAssocSemiring.toAddCommMonoidWithOne\nAddCommMonoidWithOne.mk\nNonAssocSemiring.toNatCast\nNatCast\nSemiring.toNonAssocSemiring\nNonAssocSemiring.mk\nAddMonoid\nNonAssocSemiring.toNonUnitalNonAssocSemiring\nNonAssocSemiring.toOne\nNonAssocSemiring.natCast_zero\nSemiring.natCast_zero\nNatCast.natCast\nSemiring.toNatCast\nNonAssocSemiring.natCast_succ\nSemiring.natCast_succ\nNeZero\nMulZeroClass.toZero\nNonUnitalNonAssocSemiring.toMulZeroClass\nMulZeroClass.mk\nDivisionSemiring.toSemiring\nDivisionSemiring.mk\nSemifield.toCommSemiring\nSemifield.mk\nField.toCommRing\nField.mk\nAddMonoidWithOne.toNatCast\nNatCast.mk\nDistrib.toAdd\nNonUnitalNonAssocSemiring.toDistrib\nDistrib.mk\nHDiv.mk\nDiv.div\nGroupWithZero.toDivInvMonoid\nDivInvMonoid.mk\nGroupWithZero.toDiv\nDivisionSemiring.toGroupWithZero\nGroupWithZero.mk\nDivisionSemiring.toDiv\nSemifield.toDiv\nField.toDiv\nDiv.mk\nDivInvMonoid.div'"),
  (3, `RealAnalysisI.commonTail, #[], "4c65616e2e457870722f31020100034e617400020100045265616c00050201010101000161025f400953657175656e636573045f687967ec01000001050201010101000161025f400953657175656e636573045f687967f301000001020101000d5265616c416e616c79736973490b436f6e766572676573546f000004030405000203060702010100024c54026c74010003090102010100045265616c06696e73744c5400030a0b02010100054f664e6174056f664e61740100030d010700030e0f02010100045a65726f08746f4f664e617430010003110102010100045265616c08696e73745a65726f00031213031014030c1503160702010006457869737473010100031800020101000247450267650100031a0002010009696e73744c454e617400031b1c0000031d1e0001031f2002010003416e640002010003616273010003230102010100045265616c076c6174746963650003242502010100045265616c0c696e737441646447726f757000032627020101000448537562046853756203000000032901032a01032b0102010008696e7374485375620100032d0102010100045265616c07696e737453756200032e2f032c30000a0332200331330008033435032836030c37020101000448446976046844697603000000033901033a01033b0102010008696e7374484469760100033d01020101000c446976496e764d6f6e6f696405746f4469760100033f0102010100045265616c10696e7374446976496e764d6f6e6f696400034041033e42033c4300060344450702030e4702010013696e73744f664e617441744c6561737454776f0100034901034a4702010100045265616c0b696e73744e61744361737400034b4c02010011696e73744e617441744c6561737454776f00030d00034f0f0201000c696e73744f664e61744e61740003510f035052034e53034d540348550346560338570322580009035a2003315b0007035c5d03285e030c5f036057035961050201010101000161025f400953657175656e636573045f6879679d02002162050100016e000063040100014e0000640319650501000368ceb500176605010002687600086705010002687500086805010002ceb5010169050100016201016a050100016101016b050100017601036c050100017501026d", "Nat\nReal\nRealAnalysisI.ConvergesTo\nLT.lt\nReal.instLT\nOfNat.ofNat\nZero.toOfNat0\nReal.instZero\nExists\nGE.ge\ninstLENat\nAnd\nabs\nReal.lattice\nReal.instAddGroup\nHSub.hSub\ninstHSub\nReal.instSub\nHDiv.hDiv\ninstHDiv\nDivInvMonoid.toDiv\nReal.instDivInvMonoid\ninstOfNatAtLeastTwo\nReal.instNatCast\ninstNatAtLeastTwo\ninstOfNatNat\nExists.casesOn\nAddMonoidWithOne.toNatCast\nAddCommMonoidWithOne.toAddMonoidWithOne\nNonAssocSemiring.toAddCommMonoidWithOne\nSemiring.toNonAssocSemiring\nDivisionSemiring.toSemiring\nSemifield.toDivisionSemiring\nField.toSemifield\nReal.field\nhalf_pos\nReal.linearOrder\nReal.instIsStrictOrderedRing\nExists.intro\nMax.max\nNat.instMax_mathlib\nAnd.intro\nLE.le.trans\nNat.instPreorder\nLinearOrder.toMax\nNat.instLinearOrder\nle_max_left\nle_max_right\noutParam\nNat.AtLeastTwo\nHAdd.hAdd\ninstHAdd\nHAdd.mk\nAdd.add\ninstAddNat\nAdd.mk\nNat.add\nOfNat.mk\nIsStrictOrderedRing\nReal.semiring\nSemiring\nDivisionSemiring.mk\ninferInstance\nReal.instCommSemiring\nCommSemiring\nCommRing.toCommSemiring\nCommSemiring.mk\nEq\nSemifield.toCommSemiring\nSemifield.mk\nRing.toSemiring\nCommRing.toRing\nReal.commRing\nField.toCommRing\nCommRing\nCommRing.mk\nRing\nField.mk\nCommRing.mul_comm\nField.toSemifield._proof_1\nHMul.hMul\ninstHMul\nReal.partialOrder\nPartialOrder\nPartialOrder.mk\nPreorder\nLE.le\nSemilatticeInf.toPartialOrder\nLattice.toSemilatticeInf\nSemilatticeInf.mk\nSemilatticeSup.toPartialOrder\nLattice.toSemilatticeSup\nDistribLattice.toLattice\ninstDistribLatticeOfLinearOrder\nDistribLattice.mk\nLinearOrder.toLattice\nLattice.mk\nSemilatticeSup.mk\nLinearOrder.toPartialOrder\nLattice.toLinearOrder\nLinearOrder.mk\nReal.instDistribLattice\nPreorder.mk\nLT.mk\nLT\nPreorder.toLT\nPartialOrder.toPreorder\nReal.partialOrder._proof_42\nReal.instDistribLattice._proof_55\nReal.instLE\nPreorder.toLE\nLE.mk\n_private.Mathlib.Data.Real.Basic.0.Real.le\nReal.partialOrder._proof_43\nReal.instDistribLattice._proof_56\nReal.partialOrder._proof_44\nIff\nReal.instDistribLattice._proof_57\n_private.Mathlib.Data.Real.Basic.0.Real.lt\nNot\nReal.partialOrder._proof_45\nPartialOrder.le_antisymm\nZero\nZero.mk\nMulZeroClass.toZero\nNonUnitalNonAssocSemiring.toMulZeroClass\nMulZeroClass.mk\nAddMonoid.toZero\nAddCommMonoid.toAddMonoid\nNonUnitalNonAssocSemiring.toAddCommMonoid\nNonAssocSemiring.toNonUnitalNonAssocSemiring\nNonAssocSemiring.mk\nNonUnitalSemiring.toNonUnitalNonAssocSemiring\nSemiring.toNonUnitalSemiring\nCommSemiring.toSemiring\nRing.mk\nSemiring.mk\nNonUnitalSemiring.mk\nNonUnitalNonAssocSemiring.mk\nAddCommMonoid.mk\nAddMonoid.mk\n_private.Mathlib.Data.Real.Basic.0.Real.zero\nReal.wrapped._@.Mathlib.Data.Real.Basic._hyg.355\nZero.zero\nHDiv.mk\nDiv.div\nGroupWithZero.toDivInvMonoid\nDivInvMonoid.mk\nGroupWithZero.toDiv\nDivisionSemiring.toGroupWithZero\nGroupWithZero.mk\nDivisionSemiring.toDiv\nSemifield.toDiv\nField.toDiv\nDiv.mk\nNat.le\nNat.instMax\nmaxOfLe\nMax.mk\nNatCast\nAddCommMonoidWithOne.mk\nAddMonoidWithOne.mk\nNonAssocSemiring.toNatCast\nSemiring.toNatCast"),
  (4, `RealAnalysisI.addLimit, #[`RealAnalysisI.halfBound, `RealAnalysisI.commonTail], "4c65616e2e457870722f31020100045265616c0002010100024c54026c74010003010002010100045265616c06696e73744c5400030203000103040502010100044844697604684469760300000003070003080003090002010008696e7374484469760100030b00020101000c446976496e764d6f6e6f696405746f4469760100030d0002010100045265616c10696e7374446976496e764d6f6e6f696400030e0f030c10030a11000203121302010100054f664e6174056f664e61740100031500070203161702010013696e73744f664e617441744c6561737454776f0100031900031a1702010100045265616c0b696e73744e61744361737400031b1c02010011696e73744e617441744c6561737454776f00020100034e61740003151f07000320210201000c696e73744f664e61744e617400032321032224031e25031d26031827031428030629000303122b032c2803062d020101000448416464046841646403000000032f0003300003310002010008696e737448416464010003330002010100045265616c07696e73744164640003343503323603372b0338130304390004033a3b050100026879002e3c050100026878002a3d050100017901003e050100017801003f05010002ceb5010040050201010101000161025f400953657175656e636573045f687967ec01001f00050201010101000161025f400953657175656e636573045f687967f301001f00020101000d5265616c416e616c79736973490b436f6e766572676573546f0003443b03451303162102010100045a65726f08746f4f664e617430010003480002010100045265616c08696e73745a65726f0003494a03474b03044c034d1302010006457869737473010100034f1f02010100024745026765010003511f02010009696e73744c454e617400035253000003545503560502010003416e640002010003616273010003590002010100045265616c076c61747469636500035a5b02010100045265616c0c696e737441646447726f757000035c5d020101000448537562046853756203000000035f0003600003610002010008696e737448537562010003630002010100045265616c07696e737453756200036465036266000a0368050367690008036a6b035e6c03046d000603126f037028036e7103587200090374050367750007037677035e78030479037a7103737b050201010101000161025f400953657175656e636573045f6879679d0200577c050100016e001f7d040100014e001f7e03507f0501000368ceb5004e8001050100026876004681010501000268750046820105010002ceb501008301050100016201008401050100016101008501050100017601438601050100017501428701050201010101000161025f400953657175656e636573045f687967cf02001f00050201010101000161025f400953657175656e636573045f687967d602001f0003442b038b0105036f5503378d010005038f0155038e019001040100016e001f91010344920103930139050100026876008c019401050100026875008c0195010501000162010096010501000161010097010501000176018a01980105010001750189019901050101000d5265616c416e616c79736973490a636f6d6d6f6e5461696c0088019a01050101000d5265616c416e616c79736973490968616c66426f756e6400419b01", "Real\nLT.lt\nReal.instLT\nHDiv.hDiv\ninstHDiv\nDivInvMonoid.toDiv\nReal.instDivInvMonoid\nOfNat.ofNat\ninstOfNatAtLeastTwo\nReal.instNatCast\ninstNatAtLeastTwo\nNat\ninstOfNatNat\nHAdd.hAdd\ninstHAdd\nReal.instAdd\nRealAnalysisI.ConvergesTo\nZero.toOfNat0\nReal.instZero\nExists\nGE.ge\ninstLENat\nAnd\nabs\nReal.lattice\nReal.instAddGroup\nHSub.hSub\ninstHSub\nReal.instSub\nExists.casesOn\nExists.intro\nAnd.casesOn\nTrans.trans\nLE.le\nReal.instLE\nPreorder.toLT\nReal.instPreorder\ninstTransLeLt_mathlib\nEq\ninstTransEq\nEq.mpr\nAddZeroClass.toAdd\nAddMonoid.toAddZeroClass\nSubNegMonoid.toAddMonoid\nSubtractionMonoid.toSubNegMonoid\nSubtractionCommMonoid.toSubtractionMonoid\nAddCommGroup.toDivisionAddCommMonoid\nReal.instAddCommGroup\nSubNegMonoid.toSub\nid\ncongrArg\nadd_sub_add_comm\nEq.refl\nabs_add_le\nIsOrderedAddMonoid.toAddLeftMono\nReal.instAddCommMonoid\nReal.partialOrder\nReal.instIsOrderedAddMonoid\noutParam\nNat.AtLeastTwo\nHAdd.mk\nAdd.add\ninstAddNat\nAdd.mk\nNat.add\nOfNat.mk\nTrans\nPreorder.toLE\ninferInstance\nPartialOrder.toPreorder\nPartialOrder.mk\nPreorder.mk\nLE.mk\n_private.Mathlib.Data.Real.Basic.0.Real.le\nReal.wrapped._@.Mathlib.Data.Real.Basic._hyg.2713\nSubtype\nSubtype.mk\nLT.mk\n_private.Mathlib.Data.Real.Basic.0.Real.lt\nReal.wrapped._@.Mathlib.Data.Real.Basic._hyg.2311\nHSub.mk\nSub.sub\nSubtractionCommMonoid.mk\nSubtractionMonoid.mk\nAddGroup.toSubNegMonoid\nAddCommGroup.toAddGroup\nRing.toAddCommGroup\nAddCommGroup.mk\nAddGroup.mk\nSubNegMonoid.mk\nRing.toSub\nReal.instRing\nCommRing.toRing\nReal.commRing\nCommRing.mk\nRing.mk\nSub.mk\n_private.Mathlib.Data.Real.Basic.0.Real.add\nNeg.neg\nReal.instNeg\nNeg.mk\n_private.Mathlib.Data.Real.Basic.0.Real.neg\nAddZeroClass.mk\nAddSemigroup.toAdd\nAddMonoid.toAddSemigroup\nAddCommMonoid.toAddMonoid\nNonUnitalNonAssocSemiring.toAddCommMonoid\nNonUnitalSemiring.toNonUnitalNonAssocSemiring\nSemiring.toNonUnitalSemiring\nRing.toSemiring\nSemiring.mk\nNonUnitalSemiring.mk\nNonUnitalNonAssocSemiring.mk\nAddCommMonoid.mk\nAddMonoid.mk\nAddSemigroup.mk\nAddLeftMono\nNonUnitalNonAssocCommSemiring.toNonUnitalNonAssocSemiring\nNonUnitalNonAssocCommRing.toNonUnitalNonAssocCommSemiring\nNonUnitalNonAssocCommSemiring.mk\nNonUnitalNonAssocRing.toAddCommGroup\nNonUnitalNonAssocCommRing.toNonUnitalNonAssocRing\nNonUnitalCommRing.toNonUnitalNonAssocCommRing\nNonUnitalNonAssocCommRing.mk\nNonUnitalRing.toNonUnitalNonAssocRing\nNonUnitalCommRing.toNonUnitalRing\nCommRing.toNonUnitalCommRing\nNonUnitalCommRing.mk\nNonUnitalRing.mk\nNonUnitalNonAssocRing.mk\nSemilatticeInf.toPartialOrder\nLattice.toSemilatticeInf\nSemilatticeInf.mk\nSemilatticeSup.toPartialOrder\nLattice.toSemilatticeSup\nDistribLattice.toLattice\nReal.instDistribLattice\nDistribLattice.mk\nLattice.mk\nSemilatticeSup.mk\nAddGroup\nSubNegMonoid\nAddGroupWithOne.toAddGroup\nAddMonoid\nAddSemigroup\nZero\nautoParam\nAddMonoidWithOne.toAddMonoid\nAddGroupWithOne.toAddMonoidWithOne\nRing.toAddGroupWithOne\nAddGroupWithOne.mk\nAddMonoidWithOne.mk\nRing.toNeg\nNeg\nAddGroupWithOne.toNeg\nSub\nAddGroupWithOne.toSub\nRing.sub_eq_add_neg\nAddGroupWithOne.sub_eq_add_neg\nRing.zsmul\nInt\nzsmulRec\nAddGroupWithOne.zsmul\nRing.zsmul_zero'\nAddGroupWithOne.zsmul_zero'\nRing.zsmul_succ'\nAddGroupWithOne.zsmul_succ'\nRing.zsmul_neg'\nAddGroupWithOne.zsmul_neg'\nRing.neg_add_cancel\nAddGroupWithOne.neg_add_cancel"),
  (5, `RealAnalysisI.shiftLimit, #[`RealAnalysisI.constantLimit, `RealAnalysisI.addLimit], "4c65616e2e457870722f31020100045265616c00020101000d5265616c416e616c79736973490b436f6e766572676573546f00020100034e6174000001040201010101000178025f400953657175656e636573045f687967b20100020303010400000305060501000163000007050201010101000161025f400953657175656e636573045f687967cf02000200050201010101000161025f400953657175656e636573045f687967d602000200000303010b030c03020101000448416464046841646403000000030e00030f0003100002010008696e737448416464010003120002010100045265616c07696e73744164640003131403111500060317060316180005031a0603191b040100016e00021c03011d03160b0002031f20031e21050100026876000d22050100026875000d23050100016201002405010001610100250501000176010a260501000175010927050201010101000161025f400953657175656e636573045f6879678203000200030120032a030316200004032d06032c2e040100016e00022f030130031603033220033133050100026875002b34050100016300003505010001610100360501000175012937050101000d5265616c416e616c7973697349086164644c696d6974002838050101000d5265616c416e616c79736973490d636f6e7374616e744c696d6974000839", "Real\nRealAnalysisI.ConvergesTo\nNat\nHAdd.hAdd\ninstHAdd\nReal.instAdd\noutParam\nHAdd.mk\nAdd.add\nAdd.mk\n_private.Mathlib.Data.Real.Basic.0.Real.add"),
  (6, `RealAnalysisI.uniqueLimit, #[`RealAnalysisI.halfBound, `RealAnalysisI.commonTail], "4c65616e2e457870722f31020100045265616c0002010100024c54026c74010003010002010100045265616c06696e73744c5400030203000103040502010100044844697604684469760300000003070003080003090002010008696e7374484469760100030b00020101000c446976496e764d6f6e6f696405746f4469760100030d0002010100045265616c10696e7374446976496e764d6f6e6f696400030e0f030c10030a11000203121302010100054f664e6174056f664e61740100031500070203161702010013696e73744f664e617441744c6561737454776f0100031900031a1702010100045265616c0b696e73744e61744361737400031b1c02010011696e73744e617441744c6561737454776f00020100034e61740003151f07000320210201000c696e73744f664e61744e617400032321032224031e25031d26031827031428030629000303122b032c2803062d020101000448416464046841646403000000032f0003300003310002010008696e737448416464010003330002010100045265616c07696e73744164640003343503323603372b0338130304390004033a3b050100026879002e3c050100026878002a3d050100017901003e050100017801003f05010002ceb5010040050201010101000161025f400953657175656e636573045f687967ec01001f00050201010101000161025f400953657175656e636573045f687967f301001f00020101000d5265616c416e616c79736973490b436f6e766572676573546f0003443b03451303162102010100045a65726f08746f4f664e617430010003480002010100045265616c08696e73745a65726f0003494a03474b03044c034d1302010006457869737473010100034f1f02010100024745026765010003511f02010009696e73744c454e617400035253000003545503560502010003416e640002010003616273010003590002010100045265616c076c61747469636500035a5b02010100045265616c0c696e737441646447726f757000035c5d020101000448537562046853756203000000035f0003600003610002010008696e737448537562010003630002010100045265616c07696e737453756200036465036266000a0368050367690008036a6b035e6c03046d000603126f037028036e7103587200090374050367750007037677035e78030479037a7103737b050201010101000161025f400953657175656e636573045f6879679d0200577c050100016e001f7d040100014e001f7e03507f0501000368ceb5004e8001050100026876004681010501000268750046820105010002ceb501008301050100016201008401050100016101008501050100017601438601050100017501428701050201010101000161025f400953657175656e636573045f687967b403001f00034413038a010503442b038c0105020100024571010100038e0100038f012b03900113050100026862008d019101050100026861008b01920105010001620100930105010001610100940105010001750189019501050101000d5265616c416e616c79736973490a636f6d6d6f6e5461696c0088019601050101000d5265616c416e616c79736973490968616c66426f756e6400419701", "Real\nLT.lt\nReal.instLT\nHDiv.hDiv\ninstHDiv\nDivInvMonoid.toDiv\nReal.instDivInvMonoid\nOfNat.ofNat\ninstOfNatAtLeastTwo\nReal.instNatCast\ninstNatAtLeastTwo\nNat\ninstOfNatNat\nHAdd.hAdd\ninstHAdd\nReal.instAdd\nRealAnalysisI.ConvergesTo\nZero.toOfNat0\nReal.instZero\nExists\nGE.ge\ninstLENat\nAnd\nabs\nReal.lattice\nReal.instAddGroup\nHSub.hSub\ninstHSub\nReal.instSub\nEq\nClassical.byContradiction\nNot\nletFun\nFalse\nIff.mpr\nPreorder.toLT\nPartialOrder.toPreorder\nSemilatticeInf.toPartialOrder\nLattice.toSemilatticeInf\nDistribLattice.toLattice\ninstDistribLatticeOfLinearOrder\nReal.linearOrder\nNegZeroClass.toZero\nSubNegZeroMonoid.toNegZeroClass\nSubtractionMonoid.toSubNegZeroMonoid\nAddGroup.toSubtractionMonoid\nNe\nabs_pos\nIsOrderedAddMonoid.toAddLeftMono\nReal.instAddCommMonoid\nReal.partialOrder\nReal.instIsOrderedAddMonoid\nSubNegMonoid.toSub\nAddGroup.toSubNegMonoid\nsub_ne_zero\nExists.casesOn\nAnd.casesOn\nle_rfl\nNat.instPreorder\nlt_irrefl\nReal.instPreorder\nTrans.trans\nLE.le\nReal.instLE\ninstTransLeLt_mathlib\ninstTransEq_1\nabs_sub_le\nReal.instAddCommGroup\nEq.mpr\nid\ncongrArg\nabs_sub_comm\nEq.refl\noutParam\nNat.AtLeastTwo\nHAdd.mk\nAdd.add\ninstAddNat\nAdd.mk\nNat.add\nOfNat.mk\nAddLeftMono\nAddZeroClass.toAdd\nAddMonoid.toAddZeroClass\nAddZeroClass.mk\nAddSemigroup.toAdd\nAddMonoid.toAddSemigroup\nAddCommMonoid.toAddMonoid\ninferInstance\nNonUnitalNonAssocSemiring.toAddCommMonoid\nNonUnitalNonAssocCommSemiring.toNonUnitalNonAssocSemiring\nNonUnitalNonAssocCommRing.toNonUnitalNonAssocCommSemiring\nNonUnitalNonAssocCommSemiring.mk\nNonUnitalNonAssocSemiring.mk\nAddCommMonoid.mk\nSubNegMonoid.toAddMonoid\nAddCommGroup.toAddGroup\nNonUnitalNonAssocRing.toAddCommGroup\nNonUnitalNonAssocCommRing.toNonUnitalNonAssocRing\nNonUnitalCommRing.toNonUnitalNonAssocCommRing\nNonUnitalNonAssocCommRing.mk\nNonUnitalRing.toNonUnitalNonAssocRing\nNonUnitalCommRing.toNonUnitalRing\nCommRing.toNonUnitalCommRing\nNonUnitalCommRing.mk\nNonUnitalRing.mk\nNonUnitalNonAssocRing.mk\nAddCommGroup.mk\nAddGroup.mk\nSubNegMonoid.mk\nNonUnitalSemiring.toNonUnitalNonAssocSemiring\nSemiring.toNonUnitalSemiring\nRing.toSemiring\nCommRing.toRing\nReal.commRing\nCommRing.mk\nRing.mk\nSemiring.mk\nNonUnitalSemiring.mk\nAddMonoid.mk\nAddSemigroup.mk\nAddGroupWithOne.toAddGroup\nAddMonoidWithOne.toAddMonoid\nAddGroupWithOne.toAddMonoidWithOne\nRing.toAddGroupWithOne\nAddGroupWithOne.mk\nAddMonoidWithOne.mk\nReal.instRing\nPreorder.toLE\nPartialOrder.mk\nPreorder.mk\nLE.mk\nSemilatticeInf.mk\nSemilatticeSup.toPartialOrder\nLattice.toSemilatticeSup\nDistribLattice.mk\nLinearOrder.toLattice\nLattice.mk\nSemilatticeSup.mk\nLinearOrder.toPartialOrder\nLattice.toLinearOrder\nLinearOrder.mk\nReal.instDistribLattice\nHSub.mk\nSub.sub\nAddGroupWithOne.toSub\nRing.toSub\nSub.mk\nLT.mk\nZero\nNegZeroClass.mk\nAddMonoid.toZero\nSubNegZeroMonoid.toSubNegMonoid\nSubNegZeroMonoid.mk\nSubtractionMonoid.toSubNegMonoid\nSubtractionMonoid.mk\nZero.zero\nZero.mk\nLattice\nSemilatticeSup\nPartialOrder\nMax.max\nLinearOrder.toMax\nSemilatticeSup.toMax\nMax.mk\nSemilatticeSup.sup\nReal.instMax\nle_max_left\nReal.instDistribLattice._proof_58\nle_max_right\nReal.instDistribLattice._proof_59\nmax_le\nReal.instDistribLattice._proof_60\nMin.min\nLinearOrder.toMin\nSemilatticeInf.toMin\nMin.mk\nSemilatticeInf.inf\nReal.instMin\nLattice.inf\nmin_le_left\nReal.instDistribLattice._proof_61\nmin_le_right\nReal.instDistribLattice._proof_62\nle_min\nReal.instDistribLattice._proof_63\nNat.instLinearOrder\nTrans\n_private.Mathlib.Data.Real.Basic.0.Real.le\nReal.wrapped._@.Mathlib.Data.Real.Basic._hyg.2713\nSubtype\nSubtype.mk\n_private.Mathlib.Data.Real.Basic.0.Real.lt\nReal.wrapped._@.Mathlib.Data.Real.Basic._hyg.2311\nIsOrderedAddMonoid\nAddCommMonoid\nAddMonoid\nAddCommGroup.toAddCommMonoid\nRing.toAddCommGroup\nAddCommGroup.add_comm\nPreorder\nLT\nReal.partialOrder._proof_42\nReal.instDistribLattice._proof_55\nReal.partialOrder._proof_43\nReal.instDistribLattice._proof_56\nReal.partialOrder._proof_44\nIff\nReal.instDistribLattice._proof_57\nReal.partialOrder._proof_45\nPartialOrder.le_antisymm\nAddGroup\nSubNegMonoid\nRing.toNeg\nNeg\nReal.instNeg\nNeg.mk\nAddGroupWithOne.toNeg\nSub\nRing.sub_eq_add_neg\nAddGroupWithOne.sub_eq_add_neg\nRing.zsmul\nInt\nzsmulRec\nAddGroupWithOne.zsmul\nRing.zsmul_zero'\nAddGroupWithOne.zsmul_zero'\nRing.zsmul_succ'\nAddGroupWithOne.zsmul_succ'\nRing.zsmul_neg'\nAddGroupWithOne.zsmul_neg'\nNeg.neg\nRing.neg_add_cancel\nAddGroupWithOne.neg_add_cancel"),
  (7, `RealAnalysisI.reciprocalLimit, #[], "4c65616e2e457870722f31020101000d5265616c416e616c79736973490b436f6e766572676573546f00020100034e617400020101000448446976046844697603000000020100045265616c0003020303040303050302010008696e7374484469760100030703020101000c446976496e764d6f6e6f696405746f446976010003090302010100045265616c10696e7374446976496e764d6f6e6f696400030a0b03080c03060d02010100054f664e6174056f664e61740100030f03070103101102010100034f6e6508746f4f664e617431010003130302010100045265616c07696e73744f6e6500031415031216030e17020101000448416464046841646403000000031903031a03031b0302010008696e7374484164640100031d0302010100045265616c07696e737441646400031e1f031c2002010100034e61740463617374010003220302010100045265616c0b696e73744e617443617374000323240000032526032127032817031829040100016e00012a03002b070003102d02010100045a65726f08746f4f664e6174300100032f0302010100045265616c08696e73745a65726f00033031032e32032c33", "RealAnalysisI.ConvergesTo\nNat\nHDiv.hDiv\nReal\ninstHDiv\nDivInvMonoid.toDiv\nReal.instDivInvMonoid\nOfNat.ofNat\nOne.toOfNat1\nReal.instOne\nHAdd.hAdd\ninstHAdd\nReal.instAdd\nNat.cast\nReal.instNatCast\nZero.toOfNat0\nReal.instZero\nLT.lt\nReal.instLT\nExists.casesOn\nPreorder.toLT\nPartialOrder.toPreorder\nReal.partialOrder\nAddMonoidWithOne.toNatCast\nAddCommMonoidWithOne.toAddMonoidWithOne\nNonAssocSemiring.toAddCommMonoidWithOne\nSemiring.toNonAssocSemiring\nReal.semiring\nExists\nGE.ge\ninstLENat\nabs\nReal.lattice\nReal.instAddGroup\nHSub.hSub\ninstHSub\nReal.instSub\nexists_nat_gt\nReal.instIsStrictOrderedRing\nReal.instArchimedean\nExists.intro\nletFun\nadd_pos_of_nonneg_of_pos\nAddMonoid.toAddZeroClass\nReal.instAddMonoid\nReal.instPreorder\nIsLeftCancelAdd.addLeftStrictMono_of_addLeftMono\nAddZeroClass.toAdd\nIsCancelAdd.toIsLeftCancelAdd\nIsOrderedCancelAddMonoid.toIsCancelAdd\nReal.instAddCommMonoid\nReal.instIsOrderedCancelAddMonoid\nIsOrderedAddMonoid.toAddLeftMono\nReal.instIsOrderedAddMonoid\nNat.cast_nonneg\nReal.instIsOrderedRing\nzero_lt_one\nAddZeroClass.toZero\nReal.instZeroLEOneClass\nNeZero.charZero_one\nAddGroupWithOne.toAddMonoidWithOne\nRing.toAddGroupWithOne\nReal.instRing\nIsStrictOrderedRing.toCharZero\nRing.toSemiring\nEq.mpr\nid\nEq\ncongrArg\nSubNegMonoid.toSub\nSubNegZeroMonoid.toSubNegMonoid\nSubtractionMonoid.toSubNegZeroMonoid\nSubtractionCommMonoid.toSubtractionMonoid\nAddCommGroup.toDivisionAddCommMonoid\nReal.instAddCommGroup\nNegZeroClass.toZero\nSubNegZeroMonoid.toNegZeroClass\nsub_zero\nGroupWithZero.toDivInvMonoid\nDivisionSemiring.toGroupWithZero\nSemifield.toDivisionSemiring\nField.toSemifield\nReal.field\nInvOneClass.toOne\nDivInvOneMonoid.toInvOneClass\nDivisionMonoid.toDivInvOneMonoid\nGroupWithZero.toDivisionMonoid\nabs_of_pos\nIff.mpr\nMulZeroClass.toZero\nMulZeroOneClass.toMulZeroClass\nMonoidWithZero.toMulZeroOneClass\nGroupWithZero.toMonoidWithZero\none_div_pos\nPosMulReflectLE.toPosMulReflectLT\nNonUnitalNonAssocSemiring.toMulZeroClass\nNonUnitalNonAssocCommSemiring.toNonUnitalNonAssocSemiring\nNonUnitalNonAssocCommRing.toNonUnitalNonAssocCommSemiring\nNonUnitalCommRing.toNonUnitalNonAssocCommRing\nCommRing.toNonUnitalCommRing\nReal.commRing\nPosMulStrictMono.toPosMulReflectLE\nMulZeroClass.toMul\nReal.linearOrder\nIsStrictOrderedRing.toPosMulStrictMono\nSemilatticeInf.toPartialOrder\nLattice.toSemilatticeInf\nDistribLattice.toLattice\ninstDistribLatticeOfLinearOrder\nAddMonoidWithOne.toOne\nDivisionSemiring.toSemiring\none_div_lt\nlt_of_lt_of_le\nLE.le.trans\nLE.le\nPreorder.toLE\nNat.cast_le\nLT.lt.le\nlt_add_one\noutParam\nArchimedean\nAddCommMonoid\ninferInstance\nNonUnitalNonAssocSemiring\nNonUnitalNonAssocCommSemiring.mk\nNonUnitalNonAssocSemiring.mk\nMul\nNonAssocSemiring.toNonUnitalNonAssocSemiring\nNonAssocSemiring.mk\nNonUnitalSemiring.toNonUnitalNonAssocSemiring\nSemiring.toNonUnitalSemiring\nCommSemiring.toSemiring\nReal.instCommSemiring\nCommRing.toCommSemiring\nCommSemiring.mk\nCommRing.toRing\nCommRing.mk\nRing.mk\nSemiring.mk\nNonUnitalSemiring.mk\nAddCommMonoid.mk\nSubNegMonoid.toAddMonoid\nAddMonoid\nAddGroup.toSubNegMonoid\nAddCommGroup.toAddGroup\nNonUnitalNonAssocRing.toAddCommGroup\nNonUnitalNonAssocCommRing.toNonUnitalNonAssocRing\nNonUnitalNonAssocCommRing.mk\nNonUnitalRing.toNonUnitalNonAssocRing\nNonUnitalCommRing.toNonUnitalRing\nNonUnitalCommRing.mk\nNonUnitalRing.mk\nNonUnitalNonAssocRing.mk\nAddCommGroup.mk\nAddGroup.mk\nSubNegMonoid.mk\nAddCommMonoid.toAddMonoid\nNonUnitalNonAssocSemiring.toAddCommMonoid\nAddCommGroup.add_comm\nReal.commRing._proof_13\nHAdd.mk\nAdd.add\nAddSemigroup.toAdd\nAdd.mk\nAddMonoid.toAddSemigroup\nAddMonoid.mk\nAddSemigroup.mk\nIsCancelAdd\nAdd\nAddZeroClass.mk\nAddSemigroup\nAddMonoidWithOne.toAddMonoid\nAddGroupWithOne.mk\nAddMonoidWithOne.mk\nAddLeftMono\nAddLeftStrictMono\nPartialOrder.mk\nPreorder.mk\nLT.mk\nLE.mk\nReal.instLE\n_private.Mathlib.Data.Real.Basic.0.Real.le\nNatCast\nAddCommMonoidWithOne.mk\nNonAssocSemiring.toNatCast\nSemiring.toNatCast\nZero\nMulZeroClass.mk\nAddMonoid.toZero\nZeroLEOneClass\n_private.Mathlib.Data.Real.Basic.0.Real.zero\nOfNat.mk\nReal.wrapped._@.Mathlib.Data.Real.Basic._hyg.355\nZero.zero\nZero.mk\nLE\nReal.wrapped._@.Mathlib.Data.Real.Basic._hyg.2713\nSubtype\nSubtype.mk\nIsStrictOrderedRing\nSemiring\nCharZero\nAddMonoidWithOne\nNonAssocSemiring.toOne\nOne\nNonAssocSemiring.natCast_zero\nSemiring.natCast_zero\nNatCast.natCast\nNonAssocSemiring.natCast_succ\nSemiring.natCast_succ\nNeZero\nSemiring.toOne\nOne.one\nOne.mk\nHSub.mk\nSub.sub\nSubNegZeroMonoid.mk\nSubtractionMonoid.toSubNegMonoid\nSubtractionCommMonoid.mk\nSubtractionMonoid.mk\nRing.toAddCommGroup\nRing.toSub\nSub.mk\nNeg.neg\nReal.instNeg\nNeg.mk\n_private.Mathlib.Data.Real.Basic.0.Real.neg\nNegZeroClass.mk\nAddGroupWithOne.toAddGroup\nSemilatticeInf.mk\nSemilatticeSup.toPartialOrder\nLattice.toSemilatticeSup\nReal.instDistribLattice\nDistribLattice.mk\nLattice.mk\nSemilatticeSup.mk\nPosMulStrictMono\nDistrib.toMul\nNonUnitalNonAssocSemiring.toDistrib\nDistrib.mk\nNonUnitalNonAssocSemiring.toMul\nMul.mk\nNonUnitalNonAssocRing.toMul\nPreorder\nLinearOrder.toPartialOrder\nLattice.toLinearOrder\nLinearOrder.mk\nLT\nReal.partialOrder._proof_42\nReal.instDistribLattice._proof_55\nReal.partialOrder._proof_43\nReal.instDistribLattice._proof_56\nReal.partialOrder._proof_44\nIff\nReal.instDistribLattice._proof_57\nAnd\nNot\nPosMulReflectLE\nPosMulReflectLT\nMulOneClass.toMul\nMulZeroOneClass.toMulOneClass\nMulZeroOneClass.mk\nMulOneClass.mk\nMulOneClass\nSemigroup.toMul\nMonoid.toSemigroup\nMonoidWithZero.toMonoid\nGroupWithZero.mk\nMonoidWithZero.mk\nMonoid.mk\nSemigroup.mk\nDivisionSemiring.mk\nSemifield.toCommSemiring\nSemifield.mk\nField.toCommRing\nField.mk\nMulZeroOneClass.toZero\nMonoidWithZero.toZero\nMulZeroOneClass\nAddGroup.toSubtractionMonoid\nHDiv.mk\nDiv.div\nDivInvMonoid.mk\nGroupWithZero.toDiv\nDivisionSemiring.toDiv\nSemifield.toDiv\nField.toDiv\nDiv.mk\nDivInvMonoid.div'\nInvOneClass.mk\nMonoid.toOne\nDivInvMonoid.toMonoid\nDivInvOneMonoid.toDivInvMonoid\nDivInvOneMonoid.mk\nDivisionMonoid.toDivInvMonoid\nDivisionMonoid.mk\nPartialOrder\nLinearOrder.toLattice\nReal.partialOrder._proof_45\nPartialOrder.le_antisymm\n_private.Mathlib.Data.Real.Basic.0.Real.lt\n_private.Mathlib.Data.Real.Basic.0.Real.one"),
  (10, `RealAnalysisI.boundedOfTail, #[], "4c65616e2e457870722f31020100034e617400020100045265616c00050201010101000161025f400953657175656e636573045f687967a80500000102010100024745026765010003030002010009696e73744c454e6174000304050000030607000103080902010100024c54026c740100030b0102010100045265616c06696e73744c5400030c0d020100036162730100030f0102010100045265616c076c6174746963650003101102010100045265616c0c696e737441646447726f75700003121302010100044853756204685375620300000003150103160103170102010008696e737448537562010003190102010100045265616c07696e737453756200031a1b03181c0004031e09031d1f0003032021031422030e2302010100054f664e6174056f664e61740100032501070103262702010100034f6e6508746f4f664e617431010003290102010100045265616c07696e73744f6e6500032a2b03282c03242d050201010101000161025f400953657175656e636573045f687967cb05000a2e050100016e00002f0201000645786973747301010003310102010100024c45026c65010003330102010100045265616c06696e73744c45000334350005033707031438033639033a09050100016e00003b040100014200013c03323d050100016800303e050100014e01003f05010001610101400501000175010241", "Nat\nReal\nGE.ge\ninstLENat\nLT.lt\nReal.instLT\nabs\nReal.lattice\nReal.instAddGroup\nHSub.hSub\ninstHSub\nReal.instSub\nOfNat.ofNat\nOne.toOfNat1\nReal.instOne\nExists\nLE.le\nReal.instLE\nExists.casesOn\nMembership.mem\nSet\nSet.instMembership\nupperBounds\nPreorder.toLE\nReal.instPreorder\nSet.range\nFin\nFin.val\nBddAbove\nSet.Finite.bddAbove\ninstIsDirectedLe\nReal.semiring\nReal.partialOrder\nReal.instIsOrderedRing\nReal.instArchimedean\ninstNonemptyOfInhabited\nReal.instInhabited\nSet.finite_range\nFinite.of_fintype\nFin.fintype\nExists.intro\nMax.max\nReal.instMax\nHAdd.hAdd\ninstHAdd\nReal.instAdd\nOr.casesOn\nPreorder.toLT\nPartialOrder.toPreorder\nLinearOrder.toPartialOrder\nNat.instLinearOrder\nOr\nlt_or_ge\nLE.le.trans\nFin.mk\nSet.mem_range_self\nle_max_left\nReal.linearOrder\nletFun\nSubNegMonoid.toSub\nAddGroup.toSubNegMonoid\nAddCommGroup.toAddGroup\nReal.instAddCommGroup\nDistribLattice.toLattice\ninstDistribLatticeOfLinearOrder\nabs_sub_abs_le_abs_sub\nReal.instIsOrderedAddMonoid\nLT.lt.le\nAddZeroClass.toAdd\nAddMonoid.toAddZeroClass\nSubNegMonoid.toAddMonoid\nIff.mp\nsub_le_iff_le_add\ncovariant_swap_add_of_covariant_add\nReal.instAddCommSemigroup\nIsOrderedAddMonoid.toAddLeftMono\nReal.instAddCommMonoid\nle_max_right\noutParam\nSet.Nonempty\nArchimedean\nAddCommMonoid\ninferInstance\nNonUnitalNonAssocCommSemiring.toNonUnitalNonAssocSemiring\nNonUnitalNonAssocSemiring\nNonUnitalNonAssocCommRing.toNonUnitalNonAssocCommSemiring\nNonUnitalNonAssocCommSemiring.mk\nNonUnitalNonAssocSemiring.mk\nMul\nEq\nNonAssocSemiring.toNonUnitalNonAssocSemiring\nSemiring.toNonAssocSemiring\nNonAssocSemiring.mk\nNonUnitalSemiring.toNonUnitalNonAssocSemiring\nSemiring.toNonUnitalSemiring\nCommSemiring.toSemiring\nReal.instCommSemiring\nCommRing.toCommSemiring\nCommSemiring.mk\nRing.toSemiring\nCommRing.toRing\nReal.commRing\nCommRing.mk\nRing.mk\nSemiring.mk\nNonUnitalSemiring.mk\nAddCommMonoid.mk\nAddMonoid\nNonUnitalNonAssocRing.toAddCommGroup\nNonUnitalNonAssocCommRing.toNonUnitalNonAssocRing\nNonUnitalCommRing.toNonUnitalNonAssocCommRing\nNonUnitalNonAssocCommRing.mk\nNonUnitalRing.toNonUnitalNonAssocRing\nNonUnitalCommRing.toNonUnitalRing\nCommRing.toNonUnitalCommRing\nNonUnitalCommRing.mk\nNonUnitalRing.mk\nNonUnitalNonAssocRing.mk\nAddCommGroup.mk\nAddGroup.mk\nSubNegMonoid.mk\nAddCommMonoid.toAddMonoid\nNonUnitalNonAssocSemiring.toAddCommMonoid\nAddCommGroup.add_comm\nReal.commRing._proof_13\nHAdd.mk\nAdd.add\nAddSemigroup.toAdd\nAdd.mk\nAddMonoid.toAddSemigroup\nAddMonoid.mk\nAddSemigroup.mk\nIsDirected\nPartialOrder.mk\nPreorder.mk\nLE.mk\ninstLTNat\nLinearOrder.mk\nLT.mk\nMembership.mk\nNat.zero\nNat.succ\nReal.ofCauchy\nLE\nNat.le\nLT\n_private.Mathlib.Data.Real.Basic.0.Real.lt\nLattice\nAddGroup\nSemilatticeSup.toMax\nLattice.toSemilatticeSup\nNeg.neg\nNegZeroClass.toNeg\nSubNegZeroMonoid.toNegZeroClass\nSubtractionMonoid.toSubNegZeroMonoid\nAddGroup.toSubtractionMonoid\nReal.instDistribLattice\nAddGroupWithOne.toAddGroup\nRing.toAddGroupWithOne\nReal.instRing\nHSub\nSub\nHSub.mk\nSub.sub\nSub.mk\nReal.instNeg\nOfNat\nOne\nOfNat.mk\nOne.one\nOne.mk\n_private.Mathlib.Data.Real.Basic.0.Real.one\n_private.Mathlib.Data.Real.Basic.0.Real.le\nExists.rec\nMembership\nSet.Mem\nsetOf\nPreorder\nNonempty\nSet.Finite\nSemiring\nPartialOrder\nIsOrderedRing\nReal.partialOrder._proof_42\nReal.partialOrder._proof_43\nReal.partialOrder._proof_44\nReal.partialOrder._proof_45\nInhabited\nInhabited.mk\nZero.toOfNat0\nReal.instZero\nFinite\nFintype\nFintype.mk\nFinset.mk\nMultiset.ofList\nList.finRange\nList.nodup_finRange\nList.mem_finRange\nMax\nMax.mk\n_private.Mathlib.Data.Real.Basic.0.Real.sup\nHAdd\nAdd\n_private.Mathlib.Data.Real.Basic.0.Real.add\nOr.inl\nOr.inr\nOr.rec\nLinearOrder\nNat.lt\nNat.le_refl\nNat.le_trans\nNat.lt_iff_le_not_le\nNat.le_antisymm\ninstMinNat\nNat.instMax\ninstOrdNat\nNat.le_total\nDecidableLE\nNat.decLe\nDecidableEq\ninstDecidableEqNat\nDecidableLT\nNat.decLt\nNat.instLinearOrder._proof_1\nNat.instLinearOrder._proof_2\nNat.instLinearOrder._proof_3\nLinearOrder.toMax\nLattice.toLinearOrder\nClassical.propDecidable\nSemilatticeInf.toPartialOrder\nLattice.toSemilatticeInf\nReal.leTotal_R\nSubNegMonoid\nAddCommGroup\nRing.toAddCommGroup\nDistribLattice\nDistribLattice.mk\nLinearOrder.toLattice\ninstDistribLatticeOfLinearOrder._proof_54\nIsOrderedAddMonoid\nAddCommGroup.toAddCommMonoid\nAddZeroClass\nAddZeroClass.mk\nAddMonoid.toZero\nAddMonoid.zero_add\nAddMonoid.add_zero\nIff\nAddRightMono\nAddCommSemigroup\nCovariantClass\nAddCommMagma.toAdd\nAddCommSemigroup.toAddCommMagma\nFunction.swap\nAddCommMonoid.toAddCommSemigroup\nAddLeftMono\nArchimedean.mk\nNonUnitalNonAssocCommSemiring\nNonUnitalNonAssocCommRing\nNonUnitalNonAssocRing.toMul\nNonUnitalNonAssocRing.left_distrib\nNonUnitalNonAssocRing.right_distrib\nNonUnitalNonAssocRing.zero_mul\nNonUnitalNonAssocRing.mul_zero\nNonUnitalNonAssocCommRing.mul_comm\nHMul.hMul\ninstHMul\nNonUnitalNonAssocSemiring.toMul\nMul.mk\nEq.refl\nNonAssocSemiring\nSemiring.toOne\nSemiring.one_mul\nSemiring.mul_one\nSemiring.toNatCast\nSemiring.natCast_zero\nSemiring.natCast_succ\nNatCast\nautoParam\nNatCast.natCast\ninstOfNatNat\nAddMonoidWithOne.natCast_zero._autoParam\ninstAddNat\nAddMonoidWithOne.natCast_succ._autoParam\nNonUnitalSemiring\nCommSemiring\nCommRing\nCommRing.mul_comm\nRing\nReal.commRing._proof_8\nZero.mk\nReal.commRing._proof_9\nReal.commRing._proof_10\nnsmulRec\nReal.commRing._proof_11\nReal.commRing._proof_12\nReal.instMul\nReal.commRing._proof_14\nReal.commRing._proof_15\nReal.commRing._proof_16\nReal.commRing._proof_17\nReal.commRing._proof_18\nReal.commRing._proof_19\nReal.commRing._proof_20\nNatCast.mk\nNat.cast\nCauSeq.Completion.Cauchy\nRat\nRat.instField\nRat.linearOrder\nRat.instIsStrictOrderedRing\nDivisionRing.toRing\nRat.instDivisionRing\nRat.instLattice\nRat.addGroup\nReal.equivCauchy._proof_1\nCauSeq.Completion.instNatCastCauchy\nReal.commRing._proof_21\nReal.commRing._proof_22\nnpowRec\nReal.commRing._proof_23\nReal.commRing._proof_24\nReal.commRing._proof_25\nzsmulRec\nReal.commRing._proof_26\nReal.commRing._proof_27\nReal.commRing._proof_28\nReal.commRing._proof_29\nIntCast.mk\nInt\nInt.cast\nCauSeq.Completion.instIntCastCauchy\nReal.commRing._proof_30\nReal.commRing._proof_31\nReal.commRing._proof_32\nNeg\nSubNegMonoid.sub_eq_add_neg._autoParam\ninstOfNat\nSubNegMonoid.zsmul_zero'._autoParam\ninstNatCastInt\nSubNegMonoid.zsmul_succ'._autoParam\nInt.negSucc\nSubNegMonoid.zsmul_neg'._autoParam\nIntCast\nIntCast.intCast\nAddGroupWithOne.intCast_ofNat._autoParam\nAddGroupWithOne.intCast_negSucc._autoParam\nMonoid.npow_zero._autoParam\nMonoid.npow_succ._autoParam\nNonUnitalNonAssocRing\nNonUnitalCommRing\nNonUnitalCommRing.mul_comm\nNonUnitalRing\nRing.toNeg\nRing.toSub\nCommRing.toNonUnitalCommRing._proof_26\nRing.zsmul\nCommRing.toNonUnitalCommRing._proof_27\nCommRing.toNonUnitalCommRing._proof_28\nCommRing.toNonUnitalCommRing._proof_29\nCommRing.toNonUnitalCommRing._proof_30\nCommRing.toNonUnitalCommRing._proof_31\nCommRing.toNonUnitalCommRing._proof_32\nCommRing.toNonUnitalCommRing._proof_33\nCommRing.toNonUnitalCommRing._proof_34\nCommRing.toNonUnitalCommRing._proof_35\nCommRing.toNonUnitalCommRing._proof_36\nSubNegMonoid.toNeg\nAddSemigroup\nZero\nAddMonoid.nsmul_zero._autoParam\nAddMonoid.nsmul_succ._autoParam\nIsDirected.mk\nAnd\nNot\nPreorder.lt_iff_le_not_le._autoParam\nMin\nOrd\nMin.min\nite\nLinearOrder.min_def._autoParam\nLinearOrder.max_def._autoParam\nOrdering\nOrd.compare\ncompareOfLessAndEq\nLinearOrder.compare_eq_compareOfLessAndEq._autoParam\nSemilatticeInf.mk\nSemilatticeSup.toPartialOrder\nLattice.mk\nSemilatticeSup.mk\nSemilatticeSup.sup\nReal.instDistribLattice._proof_55\nReal.instDistribLattice._proof_56\nReal.instDistribLattice._proof_57\nPartialOrder.le_antisymm\nAddMonoidWithOne.toAddMonoid\nAddGroupWithOne.toAddMonoidWithOne\nAddGroupWithOne.mk\nAddMonoidWithOne.mk\nAddGroupWithOne.toNeg\nAddGroupWithOne.toSub\nAddGroupWithOne.sub_eq_add_neg\nRing.sub_eq_add_neg\nAddGroupWithOne.zsmul\nAddGroupWithOne.zsmul_zero'\nRing.zsmul_zero'\nAddGroupWithOne.zsmul_succ'\nRing.zsmul_succ'\nAddGroupWithOne.zsmul_neg'\nRing.zsmul_neg'\nAddGroupWithOne.neg_add_cancel\nRing.neg_add_cancel\nSemilatticeSup\nReal.instDistribLattice._proof_58\nReal.instDistribLattice._proof_59\nReal.instDistribLattice._proof_60\nmax_le\nLinearOrder.toMin\nSemilatticeInf.toMin\nMin.mk\nReal.instMin\n_private.Mathlib.Data.Real.Basic.0.Real.inf\nReal.wrapped._@.Mathlib.Data.Real.Basic._hyg.3482\nSubtype\nSubtype.mk\nSemilatticeInf.inf\nLattice.inf\nReal.instDistribLattice._proof_61\nmin_le_left\nReal.instDistribLattice._proof_62\nmin_le_right\nReal.instDistribLattice._proof_63\nle_min\nAddCommMagma.mk\nAddCommSemigroup.toAddSemigroup\nAddCommSemigroup.mk"),
  (11, `RealAnalysisI.boundedOfLimit, #[`RealAnalysisI.boundedOfTail], "4c65616e2e457870722f31020100034e617400020100045265616c00050201010101000161025f400953657175656e636573045f687967a80500000102010100024745026765010003030002010009696e73744c454e6174000304050000030607000103080902010100024c54026c740100030b0102010100045265616c06696e73744c5400030c0d020100036162730100030f0102010100045265616c076c6174746963650003101102010100045265616c0c696e737441646447726f75700003121302010100044853756204685375620300000003150103160103170102010008696e737448537562010003190102010100045265616c07696e737453756200031a1b03181c0004031e09031d1f0003032021031422030e2302010100054f664e6174056f664e61740100032501070103262702010100034f6e6508746f4f664e617431010003290102010100045265616c07696e73744f6e6500032a2b03282c03242d050201010101000161025f400953657175656e636573045f687967cb05000a2e050100016e00002f0201000645786973747301010003310102010100024c45026c65010003330102010100045265616c06696e73744c45000334350005033707031438033639033a09050100016e00003b040100014200013c03323d050100016800303e050100014e01003f05010001610101400501000175010241050201010101000161025f400953657175656e636573045f687967ff05000001020101000d5265616c416e616c79736973490b436f6e766572676573546f00034409034507031e07031447033648034909050100016e00004a040100014200014b03324c05010002687500464d050100016101014e050100017501434f050101000d5265616c416e616c79736973490d626f756e6465644f665461696c004250", "Nat\nReal\nGE.ge\ninstLENat\nLT.lt\nReal.instLT\nabs\nReal.lattice\nReal.instAddGroup\nHSub.hSub\ninstHSub\nReal.instSub\nOfNat.ofNat\nOne.toOfNat1\nReal.instOne\nExists\nLE.le\nReal.instLE\nRealAnalysisI.ConvergesTo\nExists.casesOn\nzero_lt_one\nReal.instZero\nReal.partialOrder\nReal.instZeroLEOneClass\nNeZero.charZero_one\nAddGroupWithOne.toAddMonoidWithOne\nRing.toAddGroupWithOne\nReal.instRing\nIsStrictOrderedRing.toCharZero\nRing.toSemiring\nReal.instIsStrictOrderedRing\noutParam\nZeroLEOneClass\nLE\nLE.mk\nPreorder.toLE\nPartialOrder.toPreorder\nPartialOrder.mk\nPreorder.mk\n_private.Mathlib.Data.Real.Basic.0.Real.le\nReal.wrapped._@.Mathlib.Data.Real.Basic._hyg.2713\nSubtype\nSubtype.mk\nIsStrictOrderedRing\nReal.semiring\nSemiring\ninferInstance\nCommRing.toRing\nReal.commRing\nCommRing.mk\nRing.mk\nCommSemiring.toSemiring\nReal.instCommSemiring\nCommRing.toCommSemiring\nCommSemiring.mk\nCharZero\nAddCommMonoidWithOne.toAddMonoidWithOne\nAddMonoidWithOne\nNonAssocSemiring.toAddCommMonoidWithOne\nAddCommMonoidWithOne.mk\nAddGroupWithOne.mk\nAddMonoidWithOne.mk\nNonAssocSemiring.toNatCast\nNatCast\nSemiring.toNonAssocSemiring\nNonAssocSemiring.mk\nAddCommMonoid.toAddMonoid\nAddMonoid\nNonUnitalNonAssocSemiring.toAddCommMonoid\nNonAssocSemiring.toNonUnitalNonAssocSemiring\nNonUnitalSemiring.toNonUnitalNonAssocSemiring\nNonUnitalNonAssocSemiring\nNonUnitalNonAssocSemiring.mk\nAddCommMonoid\nSemiring.toNonUnitalSemiring\nNonAssocSemiring\nSemiring.mk\nOne\nEq\nautoParam\nNonUnitalSemiring.mk\nNonUnitalSemiring\nNonAssocSemiring.toOne\nNonAssocSemiring.natCast_zero\nSemiring.natCast_zero\nNatCast.natCast\nSemiring.toNatCast\nZero.toOfNat0\nNonAssocSemiring.natCast_succ\nSemiring.natCast_succ\nHAdd.hAdd\ninstHAdd\nNeZero\nAddZeroClass.toZero\nZero\nAddMonoid.toAddZeroClass\nAddZeroClass.mk\nAddMonoid.toZero\nAddMonoidWithOne.toAddMonoid\nAddCommMonoid.mk\nAddMonoid.mk\nOfNat.mk\nZero.zero\nZero.mk\nAddMonoidWithOne.toOne\nSemiring.toOne\nOne.one\nOne.mk\nPreorder.toLT\nLT.mk"),
  (12, `RealAnalysisI.limitComparison, #[`RealAnalysisI.halfBound, `RealAnalysisI.commonTail], "4c65616e2e457870722f31020100045265616c0002010100024c54026c74010003010002010100045265616c06696e73744c5400030203000103040502010100044844697604684469760300000003070003080003090002010008696e7374484469760100030b00020101000c446976496e764d6f6e6f696405746f4469760100030d0002010100045265616c10696e7374446976496e764d6f6e6f696400030e0f030c10030a11000203121302010100054f664e6174056f664e61740100031500070203161702010013696e73744f664e617441744c6561737454776f0100031900031a1702010100045265616c0b696e73744e61744361737400031b1c02010011696e73744e617441744c6561737454776f00020100034e61740003151f07000320210201000c696e73744f664e61744e617400032321032224031e25031d26031827031428030629000303122b032c2803062d020101000448416464046841646403000000032f0003300003310002010008696e737448416464010003330002010100045265616c07696e73744164640003343503323603372b0338130304390004033a3b050100026879002e3c050100026878002a3d050100017901003e050100017801003f05010002ceb5010040050201010101000161025f400953657175656e636573045f687967ec01001f00050201010101000161025f400953657175656e636573045f687967f301001f00020101000d5265616c416e616c79736973490b436f6e766572676573546f0003443b03451303162102010100045a65726f08746f4f664e617430010003480002010100045265616c08696e73745a65726f0003494a03474b03044c034d1302010006457869737473010100034f1f02010100024745026765010003511f02010009696e73744c454e617400035253000003545503560502010003416e640002010003616273010003590002010100045265616c076c61747469636500035a5b02010100045265616c0c696e737441646447726f757000035c5d020101000448537562046853756203000000035f0003600003610002010008696e737448537562010003630002010100045265616c07696e737453756200036465036266000a0368050367690008036a6b035e6c03046d000603126f037028036e7103587200090374050367750007037677035e78030479037a7103737b050201010101000161025f400953657175656e636573045f6879679d0200577c050100016e001f7d040100014e001f7e03507f0501000368ceb5004e8001050100026876004681010501000268750046820105010002ceb501008301050100016201008401050100016101008501050100017601438601050100017501428701050201010101000161025f400953657175656e636573045f687967b406001f00050201010101000161025f400953657175656e636573045f687967bb06001f0003442b038b010502010100024c45026c650100038d010002010100045265616c06696e73744c4500038e018f01036b0503900191010377050392019301050201010101000161025f400953657175656e636573045f687967e00600579401050100016e001f9501040100016b001f9601035097010390013b0399012b05010001680098019a01050100026876008c019b01050100026875008c019c01050100016201009d01050100016101009e010501000176018a019f010501000175018901a001050101000d5265616c416e616c79736973490a636f6d6d6f6e5461696c008801a101050101000d5265616c416e616c79736973490968616c66426f756e640041a201", "Real\nLT.lt\nReal.instLT\nHDiv.hDiv\ninstHDiv\nDivInvMonoid.toDiv\nReal.instDivInvMonoid\nOfNat.ofNat\ninstOfNatAtLeastTwo\nReal.instNatCast\ninstNatAtLeastTwo\nNat\ninstOfNatNat\nHAdd.hAdd\ninstHAdd\nReal.instAdd\nRealAnalysisI.ConvergesTo\nZero.toOfNat0\nReal.instZero\nExists\nGE.ge\ninstLENat\nAnd\nabs\nReal.lattice\nReal.instAddGroup\nHSub.hSub\ninstHSub\nReal.instSub\nLE.le\nReal.instLE\nClassical.byContradiction\nNot\nExists.casesOn\nFalse\nSubNegMonoid.toSub\nAddGroup.toSubNegMonoid\nIff.mpr\nNegZeroClass.toZero\nSubNegZeroMonoid.toNegZeroClass\nSubtractionMonoid.toSubNegZeroMonoid\nAddGroup.toSubtractionMonoid\nsub_pos\nIsRightCancelAdd.addRightStrictMono_of_addRightMono\nAddZeroClass.toAdd\nAddMonoid.toAddZeroClass\nSubNegMonoid.toAddMonoid\nIsCancelAdd.toIsRightCancelAdd\nIsOrderedCancelAddMonoid.toIsCancelAdd\nReal.instAddCommMonoid\nReal.partialOrder\nReal.instIsOrderedCancelAddMonoid\ncovariant_swap_add_of_covariant_add\nPreorder.toLE\nPartialOrder.toPreorder\nReal.instAddCommSemigroup\nIsOrderedAddMonoid.toAddLeftMono\nReal.instIsOrderedAddMonoid\nEq.mp\nPreorder.toLT\nLinearOrder.toPartialOrder\nReal.linearOrder\nMathlib.Tactic.PushNeg.not_le_eq\nMax.max\nNat.instMax_mathlib\nAnd.casesOn\nle_max_right\nNat.instLinearOrder\nlt_irrefl\nReal.instPreorder\nTrans.trans\ninstTransLeLt_mathlib\nEq\ninstTransEq\nEq.symm\nsub_add_sub_cancel\nadd_le_add_left\nsub_le_sub_right\nle_max_left\nAnd.right\nSemilatticeInf.toPartialOrder\nLattice.toSemilatticeInf\nDistribLattice.toLattice\ninstDistribLatticeOfLinearOrder\nAddCommGroup.toAddGroup\nReal.instAddCommGroup\nIff.mp\nabs_sub_lt_iff\nAnd.left\noutParam\nNat.AtLeastTwo\nHAdd.mk\nAdd.add\ninstAddNat\nAdd.mk\nNat.add\nOfNat.mk\nIsCancelAdd\nAdd\nAddZeroClass.mk\nAddSemigroup.toAdd\nAddMonoid.toAddSemigroup\nAddCommMonoid.toAddMonoid\nAddMonoid\nAddMonoid.mk\nAddSemigroup\nAddCommMonoid\nAddCommMonoid.mk\ninferInstance\nAddGroupWithOne.toAddGroup\nAddGroup.mk\nNonUnitalNonAssocSemiring.toAddCommMonoid\nNonUnitalNonAssocCommSemiring.toNonUnitalNonAssocSemiring\nNonUnitalNonAssocSemiring\nNonUnitalNonAssocSemiring.mk\nNonUnitalNonAssocCommRing.toNonUnitalNonAssocCommSemiring\nNonUnitalNonAssocCommSemiring.mk\nSubNegMonoid.mk\nSubNegMonoid\nNonUnitalNonAssocRing.toAddCommGroup\nNonUnitalNonAssocCommRing.toNonUnitalNonAssocRing\nNonUnitalCommRing.toNonUnitalNonAssocCommRing\nNonUnitalNonAssocCommRing.mk\nNonUnitalRing.toNonUnitalNonAssocRing\nNonUnitalCommRing.toNonUnitalRing\nCommRing.toNonUnitalCommRing\nNonUnitalCommRing.mk\nNonUnitalRing.mk\nNonUnitalNonAssocRing.mk\nAddCommGroup.mk\nNonUnitalSemiring.toNonUnitalNonAssocSemiring\nSemiring.toNonUnitalSemiring\nRing.toSemiring\nCommRing.toRing\nReal.commRing\nCommRing.mk\nRing.mk\nSemiring.mk\nNonUnitalSemiring.mk\nZero\nautoParam\nAddMonoidWithOne.toAddMonoid\nAddGroupWithOne.toAddMonoidWithOne\nRing.toAddGroupWithOne\nAddGroupWithOne.mk\nAddMonoidWithOne.mk\nNonUnitalSemiring\nSemiring\nReal.instRing\nRing\nAddLeftMono\nAddCommMagma.toAdd\nAddSemigroup.mk\nAddCommSemigroup.toAddCommMagma\nAddCommMagma.mk\nAddCommSemigroup.toAddSemigroup\nAddCommMonoid.toAddCommSemigroup\nAddCommSemigroup.mk\nCovariantClass\nAddRightMono\nFunction.swap\nAddRightStrictMono\nPartialOrder.mk\nPreorder.mk\nLT.mk\nLattice.toLinearOrder\nLinearOrder.mk\nSemilatticeInf.mk\nSemilatticeSup.toPartialOrder\nLattice.toSemilatticeSup\nReal.instDistribLattice\nDistribLattice.mk\nLattice.mk\nSemilatticeSup.mk\nLE.mk\nNegZeroClass.mk\nAddMonoid.toZero\nSubNegZeroMonoid.toSubNegMonoid\nSubNegZeroMonoid.mk\nSubtractionMonoid.toSubNegMonoid\nSubtractionMonoid.mk\nZero.zero\nZero.mk\nNat.le\nLinearOrder.toMax\nNat.instMax\nmaxOfLe\nMax.mk\nTrans\n_private.Mathlib.Data.Real.Basic.0.Real.le\nReal.wrapped._@.Mathlib.Data.Real.Basic._hyg.2713\nSubtype\nSubtype.mk\n_private.Mathlib.Data.Real.Basic.0.Real.lt\nReal.wrapped._@.Mathlib.Data.Real.Basic._hyg.2311\nHSub.mk\nSub.sub\nAddGroupWithOne.toSub\nRing.toSub\nSub.mk\nIsOrderedAddMonoid\nAddCommGroup.toAddCommMonoid\nRing.toAddCommGroup\nAddCommGroup.add_comm\nPartialOrder\nLinearOrder.toLattice\nPreorder\nLT\nReal.partialOrder._proof_42\nReal.instDistribLattice._proof_55\nReal.partialOrder._proof_43\nReal.instDistribLattice._proof_56\nReal.partialOrder._proof_44\nIff\nReal.instDistribLattice._proof_57\nReal.partialOrder._proof_45\nPartialOrder.le_antisymm\nAddGroup\nAddGroupWithOne.toNeg\nNeg\nSub\nAddGroupWithOne.sub_eq_add_neg\nRing.sub_eq_add_neg\nAddGroupWithOne.zsmul\nInt\nAddGroupWithOne.zsmul_zero'\nRing.zsmul_zero'\nAddGroupWithOne.zsmul_succ'\nRing.zsmul_succ'\nAddGroupWithOne.zsmul_neg'\nRing.zsmul_neg'\nNeg.neg\nRing.toNeg\nAddGroupWithOne.neg_add_cancel\nRing.neg_add_cancel\nLattice\nSemilatticeSup\nSemilatticeSup.toMax\nReal.instMax\n_private.Mathlib.Data.Real.Basic.0.Real.sup\nReal.wrapped._@.Mathlib.Data.Real.Basic._hyg.3258\nSemilatticeSup.sup\nReal.instDistribLattice._proof_58\nReal.instDistribLattice._proof_59\nReal.instDistribLattice._proof_60\nmax_le\nMin.min\nLinearOrder.toMin\nSemilatticeInf.toMin\nMin.mk\nReal.instMin\n_private.Mathlib.Data.Real.Basic.0.Real.inf\nReal.wrapped._@.Mathlib.Data.Real.Basic._hyg.3482\nSemilatticeInf.inf\nLattice.inf\nReal.instDistribLattice._proof_61\nmin_le_left\nReal.instDistribLattice._proof_62\nmin_le_right\nReal.instDistribLattice._proof_63\nle_min"),
  (13, `RealAnalysisI.squeezeLimit, #[], "4c65616e2e457870722f31020100034e617400020100045265616c00050201010101000161025f400953657175656e636573045f687967ff06000001050201010101000161025f400953657175656e636573045f6879678607000001050201010101000161025f400953657175656e636573045f6879678d07000001020101000d5265616c416e616c79736973490b436f6e766572676573546f0000030305060000030708000203050a0001030b0c02010006457869737473010100030e0002010100024745026765010003100002010009696e73744c454e61740003111203130803140c02010003416e640002010100024c45026c65010003170102010100045265616c06696e73744c45000318190008031b0c031a1c0007031e0c031d1f031620031a1f000603230c032224032125050201010101000161025f400953657175656e636573045f687967ab07001526050100016e000027040100016b000028030f29000503052b032c060501000168002a2d050100026877000d2e05010002687500092f0501000161010130050100017701043105010001760103320501000175010233", "Nat\nReal\nRealAnalysisI.ConvergesTo\nExists\nGE.ge\ninstLENat\nAnd\nLE.le\nReal.instLE\nLT.lt\nReal.instLT\nOfNat.ofNat\nZero.toOfNat0\nReal.instZero\nExists.casesOn\nabs\nReal.lattice\nReal.instAddGroup\nHSub.hSub\ninstHSub\nReal.instSub\nExists.intro\nMax.max\nNat.instMax_mathlib\nAnd.casesOn\nPreorder.toLE\nPartialOrder.toPreorder\nSemilatticeInf.toPartialOrder\nLattice.toSemilatticeInf\nDistribLattice.toLattice\ninstDistribLatticeOfLinearOrder\nNat.instLinearOrder\nIff.mp\nSemilatticeSup.toMax\nLattice.toSemilatticeSup\nmax_le_iff\nIff.mpr\nPreorder.toLT\nReal.linearOrder\nAddCommGroup.toAddGroup\nReal.instAddCommGroup\nSubNegMonoid.toSub\nAddGroup.toSubNegMonoid\nabs_sub_lt_iff\nReal.instIsOrderedAddMonoid\nAnd.intro\nLE.le.trans_lt\nReal.instPreorder\nsub_le_sub_right\ncovariant_swap_add_of_covariant_add\nReal.instAddCommSemigroup\nIsOrderedAddMonoid.toAddLeftMono\nReal.instAddCommMonoid\nReal.partialOrder\nAnd.left\nsub_le_sub_left\nAnd.right\noutParam\nSemilatticeInf.mk\nSemilatticeSup.toPartialOrder\nDistribLattice.mk\nLinearOrder.toLattice\nLattice.mk\nSemilatticeSup.mk\nLinearOrder.toPartialOrder\nLinearOrder.mk\nPartialOrder.mk\nPreorder.mk\nLE.mk\nNat.le\ninferInstance\nNat.instMax\nmaxOfLe\nMax.mk\nite\nDecidable.casesOn\nDecidable.rec\nDecidable\nNot\nSemilatticeSup.sup\nLinearOrder.toMax\nIsOrderedAddMonoid\nAddCommMonoid\nNonUnitalNonAssocSemiring.toAddCommMonoid\nNonUnitalNonAssocCommSemiring.toNonUnitalNonAssocSemiring\nNonUnitalNonAssocCommRing.toNonUnitalNonAssocCommSemiring\nNonUnitalNonAssocCommSemiring.mk\nNonUnitalNonAssocSemiring.mk\nAddCommMonoid.mk\nAddMonoid\nEq\nAddCommGroup.toAddCommMonoid\nSubNegMonoid.toAddMonoid\nAddGroup\nAddGroup.mk\nSubNegMonoid\nNonUnitalNonAssocRing.toAddCommGroup\nAddCommGroup\nAddCommGroup.mk\nNonUnitalNonAssocCommRing.toNonUnitalNonAssocRing\nNonUnitalCommRing.toNonUnitalNonAssocCommRing\nNonUnitalNonAssocCommRing.mk\nNonUnitalRing.toNonUnitalNonAssocRing\nNonUnitalCommRing.toNonUnitalRing\nCommRing.toNonUnitalCommRing\nNonUnitalCommRing.mk\nNonUnitalRing.mk\nNonUnitalNonAssocRing.mk\nRing.toAddCommGroup\nSubNegMonoid.mk\nAddCommMonoid.toAddMonoid\nNonUnitalSemiring.toNonUnitalNonAssocSemiring\nNonUnitalNonAssocSemiring\nSemiring.toNonUnitalSemiring\nNonUnitalSemiring\nNonUnitalSemiring.mk\nRing.toSemiring\nSemiring\nSemiring.mk\nCommRing.toRing\nReal.instRing\nRing\nRing.mk\nReal.commRing\nCommRing.mk\nRing.toNeg\nNeg\nRing.toSub\nSub\nCommRing.toNonUnitalCommRing._proof_26\nRing.sub_eq_add_neg\nHAdd.hAdd\ninstHAdd\nRing.zsmul\nInt\nCommRing.toNonUnitalCommRing._proof_27\nRing.zsmul_zero'\nCommRing.toNonUnitalCommRing._proof_28\nRing.zsmul_succ'\nCommRing.toNonUnitalCommRing._proof_29\nRing.zsmul_neg'\nNeg.neg\nCommRing.toNonUnitalCommRing._proof_30\nRing.neg_add_cancel\nAddCommGroup.add_comm\nPartialOrder\nLattice.toLinearOrder\nReal.instDistribLattice\nPreorder\nLT.mk\nLT\nReal.partialOrder._proof_42\nReal.instDistribLattice._proof_55\n_private.Mathlib.Data.Real.Basic.0.Real.le\nReal.partialOrder._proof_43\nReal.instDistribLattice._proof_56\nReal.partialOrder._proof_44\nIff\nReal.instDistribLattice._proof_57\n_private.Mathlib.Data.Real.Basic.0.Real.lt\nReal.partialOrder._proof_45\nPartialOrder.le_antisymm\nAddLeftMono\nHAdd.mk\nAdd.add\nAddZeroClass.toAdd\nAddCommMagma.toAdd\nAddMonoid.toAddZeroClass\nAddZeroClass.mk\nAddSemigroup.toAdd\nAddMonoid.toAddSemigroup\nAddMonoid.mk\nAddSemigroup.mk\nAdd.mk\nAddCommSemigroup.toAddCommMagma\nAddCommMagma.mk\nAddCommSemigroup.toAddSemigroup\nAddCommMonoid.toAddCommSemigroup\nAddCommSemigroup.mk\nCovariantClass\nAddRightMono\nFunction.swap\nAddGroupWithOne.toAddGroup\nAddMonoidWithOne.toAddMonoid\nAddGroupWithOne.toAddMonoidWithOne\nRing.toAddGroupWithOne\nAddGroupWithOne.mk\nAddMonoidWithOne.mk\nHSub.mk\nSub.sub\nSub.mk\nAddGroupWithOne.toNeg\nAddGroupWithOne.toSub\nAddGroupWithOne.sub_eq_add_neg\nAddGroupWithOne.zsmul\nAddGroupWithOne.zsmul_zero'\nAddGroupWithOne.zsmul_succ'\nAddGroupWithOne.zsmul_neg'\nAddGroupWithOne.neg_add_cancel\nLattice\nSemilatticeSup\nReal.instMax\n_private.Mathlib.Data.Real.Basic.0.Real.sup\nReal.instDistribLattice._proof_58\nle_max_left\nReal.instDistribLattice._proof_59\nle_max_right\nReal.instDistribLattice._proof_60\nmax_le\nMin.min\nLinearOrder.toMin\nSemilatticeInf.toMin\nMin.mk\nReal.instMin\n_private.Mathlib.Data.Real.Basic.0.Real.inf\nReal.wrapped._@.Mathlib.Data.Real.Basic._hyg.3482\nSubtype\nSubtype.mk\nSemilatticeInf.inf\nLattice.inf\nReal.instDistribLattice._proof_61\nmin_le_left\nReal.instDistribLattice._proof_62\nmin_le_right\nReal.instDistribLattice._proof_63\nle_min"),
  (14, `RealAnalysisI.subsequenceLimit, #[], "4c65616e2e457870722f31020100034e617400020100045265616c00050201010101000161025f400953657175656e636573045f687967d207000001020101000d5265616c416e616c79736973490b436f6e766572676573546f0000010303040000030506050201010101000161025f400953657175656e636573045f687967f0070000000201000a5374726963744d6f6e6f020000030900030a0002010100034e61740c696e73745072656f7264657200030b0c030d0c030e06020101000846756e6374696f6e04636f6d7003010001000100031000031100031201000403131403150403031600030317180501000368cf86000f1905010002cf8601081a05010002687500071b050100016101011c050100017501021d", "Nat\nReal\nRealAnalysisI.ConvergesTo\nStrictMono\nNat.instPreorder\nFunction.comp\nLT.lt\nReal.instLT\nOfNat.ofNat\nZero.toOfNat0\nReal.instZero\nExists.casesOn\nGE.ge\ninstLENat\nabs\nReal.lattice\nReal.instAddGroup\nHSub.hSub\ninstHSub\nReal.instSub\nExists\nExists.intro\nLE.le.trans\nStrictMono.id_le\nNat.instLinearOrder\ninstWellFoundedLTNat\noutParam\nLE\nLE.mk\nPreorder.toLE\ninferInstance\nPartialOrder.toPreorder\nLinearOrder.toPartialOrder\nLinearOrder.mk\nPartialOrder.mk\nPreorder.mk\nWellFoundedLT\ninstLTNat\nPreorder.toLT\nLT.mk\nSemilatticeInf.toPartialOrder\nLattice.toSemilatticeInf\nSemilatticeInf.mk\nSemilatticeSup.toPartialOrder\nLattice.toSemilatticeSup\nDistribLattice.toLattice\ninstDistribLatticeOfLinearOrder\nDistribLattice.mk\nLinearOrder.toLattice\nLattice.mk\nSemilatticeSup.mk\nPreorder\nNat.zero\nNat.succ\nReal.ofCauchy\nLT\n_private.Mathlib.Data.Real.Basic.0.Real.lt\nOfNat\nZero\nOfNat.mk\nZero.zero\nZero.mk\n_private.Mathlib.Data.Real.Basic.0.Real.zero\nExists.rec\nLE.le\nNat.le\nLattice\nAddGroup\nMax.max\nSemilatticeSup.toMax\nNeg.neg\nNegZeroClass.toNeg\nSubNegZeroMonoid.toNegZeroClass\nSubtractionMonoid.toSubNegZeroMonoid\nAddGroup.toSubtractionMonoid\nReal.instDistribLattice\nAddGroupWithOne.toAddGroup\nRing.toAddGroupWithOne\nReal.instRing\nHSub\nSub\nHSub.mk\nSub.sub\nSub.mk\nHAdd.hAdd\ninstHAdd\nReal.instAdd\nReal.instNeg\nLinearOrder\nPi.hasLe\nid\nNat.lt\nNat.le_refl\nNat.le_trans\nNat.lt_iff_le_not_le\nNat.le_antisymm\ninstMinNat\nNat.instMax\ninstOrdNat\nNat.le_total\nDecidableLE\nNat.decLe\nDecidableEq\ninstDecidableEqNat\nDecidableLT\nNat.decLt\nNat.instLinearOrder._proof_1\nNat.instLinearOrder._proof_2\nNat.instLinearOrder._proof_3\nPartialOrder\nMin\nMax\nOrd\nOr\nautoParam\nEq\nMin.min\nite\nLinearOrder.min_def._autoParam\nLinearOrder.max_def._autoParam\nOrdering\nOrd.compare\ncompareOfLessAndEq\nLinearOrder.compare_eq_compareOfLessAndEq._autoParam\nIff\nAnd\nNot\nPreorder.lt_iff_le_not_le._autoParam\nIsWellFounded\nSemilatticeInf\nLattice.inf\nLattice.inf_le_left\nLattice.inf_le_right\nLattice.le_inf\nSemilatticeSup\nDistribLattice\ninstDistribLatticeOfLinearOrder._proof_54\nSemilatticeInf.toMin\nLinearOrder.toMax\nle_max_left\nle_max_right\nmax_le\nLinearOrder.toMin\nmin_le_left\nmin_le_right\nle_min\nHAdd.mk\nAdd.add\nAdd.mk\n_private.Mathlib.Data.Real.Basic.0.Real.add"),
  (17, `RealAnalysisI.monotoneLimit, #[], "4c65616e2e457870722f31020100034e617400020100045265616c00050201010101000161025f400953657175656e636573045f687967f508000001020100084d6f6e6f746f6e6502000003030003040102010100034e61740c696e73745072656f726465720003050602010100045265616c0c696e73745072656f7264657200030708000003090a0201000842646441626f76650100030c0102010100045265616c06696e73744c4500030d0e02010100035365740572616e6765020001000310010311000001031213030f14020101000d5265616c416e616c79736973490b436f6e766572676573546f00000203161702010100065375705365740473537570010003190102010100045265616c0a696e737453757053657400031a1b031217031c1d03181e05010002686200151f05010002686d000b200501000175010221", "Nat\nReal\nMonotone\nNat.instPreorder\nReal.instPreorder\nBddAbove\nReal.instLE\nSet.range\nRealAnalysisI.ConvergesTo\nSupSet.sSup\nReal.instSupSet\nLT.lt\nReal.instLT\nOfNat.ofNat\nZero.toOfNat0\nReal.instZero\nExists.casesOn\nAnd\nMembership.mem\nSet\nSet.instMembership\nPreorder.toLT\nPartialOrder.toPreorder\nSemilatticeInf.toPartialOrder\nLattice.toSemilatticeInf\nConditionallyCompleteLattice.toLattice\nConditionallyCompleteLinearOrder.toConditionallyCompleteLattice\nReal.instConditionallyCompleteLinearOrder\nHSub.hSub\ninstHSub\nSubNegMonoid.toSub\nAddGroup.toSubNegMonoid\nReal.instAddGroup\nConditionallyCompleteLattice.toSupSet\nExists\nGE.ge\ninstLENat\nabs\nReal.lattice\nReal.instSub\nexists_lt_of_lt_csSup\nSet.range_nonempty\ninstNonemptyOfInhabited\ninstInhabitedNat\nsub_lt_self\nIsLeftCancelAdd.addLeftStrictMono_of_addLeftMono\nAddZeroClass.toAdd\nAddMonoid.toAddZeroClass\nSubNegMonoid.toAddMonoid\nIsCancelAdd.toIsLeftCancelAdd\nIsOrderedCancelAddMonoid.toIsCancelAdd\nReal.instAddCommMonoid\nReal.partialOrder\nReal.instIsOrderedCancelAddMonoid\nIsOrderedAddMonoid.toAddLeftMono\nReal.instIsOrderedAddMonoid\nAnd.casesOn\nEq\nEq.ndrec\nExists.intro\nletFun\nLE.le\nPreorder.toLE\nle_csSup\nSet.mem_range_self\nEq.mpr\nid\ncongrArg\nabs_sub_comm\nabs_of_nonneg\nIff.mpr\nNegZeroClass.toZero\nSubNegZeroMonoid.toNegZeroClass\nSubtractionMonoid.toSubNegZeroMonoid\nAddGroup.toSubtractionMonoid\nsub_nonneg\ncovariant_swap_add_of_covariant_add\nReal.instAddCommSemigroup\nIff.mp\nAddCommGroup.toAddGroup\nReal.instAddCommGroup\nsub_lt_comm\nLT.lt.trans_le\noutParam\nIsCancelAdd\nAdd\nAddZeroClass.mk\nAddSemigroup.toAdd\nAddMonoid.toAddSemigroup\nAddCommMonoid.toAddMonoid\nAddMonoid\nAddMonoid.mk\nAddSemigroup\nAddCommMonoid\nAddCommMonoid.mk\ninferInstance\nAddGroupWithOne.toAddGroup\nAddGroup.mk\nNonUnitalNonAssocSemiring.toAddCommMonoid\nNonUnitalNonAssocCommSemiring.toNonUnitalNonAssocSemiring\nNonUnitalNonAssocSemiring\nNonUnitalNonAssocSemiring.mk\nNonUnitalNonAssocCommRing.toNonUnitalNonAssocCommSemiring\nNonUnitalNonAssocCommSemiring.mk\nSubNegMonoid.mk\nSubNegMonoid\nNonUnitalNonAssocRing.toAddCommGroup\nNonUnitalNonAssocCommRing.toNonUnitalNonAssocRing\nNonUnitalCommRing.toNonUnitalNonAssocCommRing\nNonUnitalNonAssocCommRing.mk\nNonUnitalRing.toNonUnitalNonAssocRing\nNonUnitalCommRing.toNonUnitalRing\nCommRing.toNonUnitalCommRing\nNonUnitalCommRing.mk\nNonUnitalRing.mk\nNonUnitalNonAssocRing.mk\nAddCommGroup.mk\nNonUnitalSemiring.toNonUnitalNonAssocSemiring\nSemiring.toNonUnitalSemiring\nRing.toSemiring\nCommRing.toRing\nReal.commRing\nCommRing.mk\nRing.mk\nSemiring.mk\nNonUnitalSemiring.mk\nZero\nautoParam\nAddMonoidWithOne.toAddMonoid\nAddGroupWithOne.toAddMonoidWithOne\nRing.toAddGroupWithOne\nAddGroupWithOne.mk\nAddMonoidWithOne.mk\nNonUnitalSemiring\nSemiring\nReal.instRing\nRing\nAddLeftMono\nAddLeftStrictMono\nPartialOrder.mk\nPreorder.mk\nLT.mk\nSemilatticeInf.mk\nSemilatticeSup.toPartialOrder\nLattice.toSemilatticeSup\nConditionallyCompleteLinearOrder.mk\nConditionallyCompleteLattice.mk\nLattice.mk\nSemilatticeSup.mk\nLinearOrder.toPartialOrder\nReal.linearOrder\nLattice.toLinearOrder\nLinearOrder.mk\nDistribLattice.toLattice\nReal.instDistribLattice\nDistribLattice.mk\nNegZeroClass.mk\nZero.mk\nAddMonoid.toZero\nSubNegZeroMonoid.toSubNegMonoid\nSubNegZeroMonoid.mk\nSubtractionMonoid.toSubNegMonoid\nSubtractionMonoid.mk\n_private.Mathlib.Data.Real.Basic.0.Real.zero\nOfNat.mk\nReal.wrapped._@.Mathlib.Data.Real.Basic._hyg.355\nZero.zero\nMembership.mk\nSet.Mem\nsetOf\nLE\n_private.Mathlib.Data.Real.Basic.0.Real.le\nReal.wrapped._@.Mathlib.Data.Real.Basic._hyg.2713\nSubtype\nSubtype.mk\nLE.mk\nHSub.mk\nSub.sub\nAddGroupWithOne.toSub\nRing.toSub\nSub.mk\nHAdd.hAdd\ninstHAdd\nHAdd.mk\nAdd.add\nAddCommMagma.toAdd\nAddSemigroup.mk\nAdd.mk\nAddCommSemigroup.toAddCommMagma\nAddCommMagma.mk\nAddCommSemigroup.toAddSemigroup\nAddCommMonoid.toAddCommSemigroup\nAddCommSemigroup.mk\nCovariantClass\nAddRightMono\nReal.instAdd\n_private.Mathlib.Data.Real.Basic.0.Real.add\nSupSet.mk\nLattice\nSemilatticeSup\nPartialOrder\nSemilatticeSup.sup\nReal.instConditionallyCompleteLinearOrder._proof_2\nReal.instDistribLattice._proof_58\nReal.instConditionallyCompleteLinearOrder._proof_3\nReal.instDistribLattice._proof_59\nReal.instConditionallyCompleteLinearOrder._proof_4\nReal.instDistribLattice._proof_60\nLattice.inf\nLattice.inf_le_left\nReal.instDistribLattice._proof_61\nLattice.inf_le_right\nReal.instDistribLattice._proof_62\nLattice.le_inf\nReal.instDistribLattice._proof_63\nRing.toAddCommGroup\nNat.instLinearOrder"),
  (18, `RealAnalysisI.monotoneConvergesIff, #[`RealAnalysisI.boundedOfLimit, `RealAnalysisI.monotoneLimit], "4c65616e2e457870722f31020100034e617400020100045265616c00050201010101000161025f400953657175656e636573045f687967ff05000001020101000d5265616c416e616c79736973490b436f6e766572676573546f00000103030400000305060201000645786973747301010003080102010100024c45026c650100030a0102010100045265616c06696e73744c4500030b0c020100036162730100030e0102010100045265616c076c61747469636500030f1002010100045265616c0c696e737441646447726f7570000311120004031406031315030d16031704050100016e000018040100014200011903091a05010002687500071b050100016101011c050100017501021d050201010101000161025f400953657175656e636573045f687967f508000001020100084d6f6e6f746f6e6502000003200003210102010100034e61740c696e73745072656f726465720003222302010100045265616c0c696e73745072656f72646572000324250326060201000842646441626f7665010003280103290c02010100035365740572616e676502000100032b01032c00032d04032a2e000203033002010100065375705365740473537570010003320102010100045265616c0a696e737453757053657400033334032d30033536033137050100026862002f3805010002686d0027390501000175011f3a050201010101000161025f400953657175656e636573045f687967a2090000010201000349666600033106040100016100013e03093f033d4003412f05010002686d0027420501000175013c43050101000d5265616c416e616c79736973490d6d6f6e6f746f6e654c696d6974003b44050101000d5265616c416e616c79736973490e626f756e6465644f664c696d6974001e45", "Nat\nReal\nRealAnalysisI.ConvergesTo\nExists\nLE.le\nReal.instLE\nabs\nReal.lattice\nReal.instAddGroup\nMonotone\nNat.instPreorder\nReal.instPreorder\nBddAbove\nSet.range\nSupSet.sSup\nReal.instSupSet\nIff\nIff.intro\nExists.casesOn\nExists.intro\nMembership.mem\nSet\nSet.instMembership\nupperBounds\nEq\nEq.ndrec\nLE.le.trans\nPartialOrder.toPreorder\nSemilatticeInf.toPartialOrder\nLattice.toSemilatticeInf\nle_abs_self\noutParam\nMembership.mk\nSet.Mem\nsetOf\nPreorder.toLE\nLE.mk\nSemilatticeInf.mk\nSemilatticeSup.toPartialOrder\nLattice.toSemilatticeSup\ninferInstance\nDistribLattice.toLattice\nReal.instDistribLattice\nDistribLattice.mk\nLattice.mk\nSemilatticeSup.mk\nPartialOrder.mk\nPreorder.mk\n_private.Mathlib.Data.Real.Basic.0.Real.le\nSet.Nonempty"),
  (19, `RealAnalysisI.cauchyOfLimit, #[`RealAnalysisI.halfBound], "4c65616e2e457870722f31020100045265616c0002010100024c54026c74010003010002010100045265616c06696e73744c5400030203000103040502010100044844697604684469760300000003070003080003090002010008696e7374484469760100030b00020101000c446976496e764d6f6e6f696405746f4469760100030d0002010100045265616c10696e7374446976496e764d6f6e6f696400030e0f030c10030a11000203121302010100054f664e6174056f664e61740100031500070203161702010013696e73744f664e617441744c6561737454776f0100031900031a1702010100045265616c0b696e73744e61744361737400031b1c02010011696e73744e617441744c6561737454776f00020100034e61740003151f07000320210201000c696e73744f664e61744e617400032321032224031e25031d26031827031428030629000303122b032c2803062d020101000448416464046841646403000000032f0003300003310002010008696e737448416464010003330002010100045265616c07696e73744164640003343503323603372b0338130304390004033a3b050100026879002e3c050100026878002a3d050100017901003e050100017801003f05010002ceb5010040050201010101000161025f400953657175656e636573045f687967c90a001f00020101000d5265616c416e616c79736973490b436f6e766572676573546f000343050000034445020101000d5265616c416e616c79736973490e43617563687953657175656e6365000347130501000268750046480501000161010049050100017501424a050101000d5265616c416e616c79736973490968616c66426f756e6400414b", "Real\nLT.lt\nReal.instLT\nHDiv.hDiv\ninstHDiv\nDivInvMonoid.toDiv\nReal.instDivInvMonoid\nOfNat.ofNat\ninstOfNatAtLeastTwo\nReal.instNatCast\ninstNatAtLeastTwo\nNat\ninstOfNatNat\nHAdd.hAdd\ninstHAdd\nReal.instAdd\nRealAnalysisI.ConvergesTo\nRealAnalysisI.CauchySequence\nZero.toOfNat0\nReal.instZero\nExists.casesOn\nGE.ge\ninstLENat\nabs\nReal.lattice\nReal.instAddGroup\nHSub.hSub\ninstHSub\nReal.instSub\nAddMonoidWithOne.toNatCast\nAddCommMonoidWithOne.toAddMonoidWithOne\nNonAssocSemiring.toAddCommMonoidWithOne\nSemiring.toNonAssocSemiring\nDivisionSemiring.toSemiring\nSemifield.toDivisionSemiring\nField.toSemifield\nReal.field\nExists\nhalf_pos\nReal.linearOrder\nReal.instIsStrictOrderedRing\nExists.intro\nletFun\nLE.le.trans_lt\nReal.instPreorder\nDistribLattice.toLattice\ninstDistribLatticeOfLinearOrder\nAddCommGroup.toAddGroup\nReal.instAddCommGroup\nSubNegMonoid.toSub\nAddGroup.toSubNegMonoid\nAddZeroClass.toAdd\nAddMonoid.toAddZeroClass\nSubNegMonoid.toAddMonoid\nabs_sub_le\nReal.instIsOrderedAddMonoid\nEq.mp\ncongrArg\nabs_sub_comm\noutParam\nNat.AtLeastTwo\nHAdd.mk\nAdd.add\ninstAddNat\nAdd.mk\nNat.add\nOfNat.mk\nIsStrictOrderedRing\nReal.semiring\nSemiring\nDivisionSemiring.mk\ninferInstance\nReal.instCommSemiring\nCommSemiring\nCommRing.toCommSemiring\nCommSemiring.mk\nEq\nSemifield.toCommSemiring\nSemifield.mk\nRing.toSemiring\nCommRing.toRing\nReal.commRing\nField.toCommRing\nCommRing\nCommRing.mk\nRing\nField.mk\nCommRing.mul_comm\nField.toSemifield._proof_1\nHMul.hMul\ninstHMul\nReal.partialOrder\nPartialOrder\nPartialOrder.mk\nPreorder\nLE.le\nSemilatticeInf.toPartialOrder\nLattice.toSemilatticeInf\nSemilatticeInf.mk\nSemilatticeSup.toPartialOrder\nLattice.toSemilatticeSup\nDistribLattice.mk\nLinearOrder.toLattice\nLattice.mk\nSemilatticeSup.mk\nLinearOrder.toPartialOrder\nLattice.toLinearOrder\nLinearOrder.mk\nReal.instDistribLattice\nPreorder.mk\nLT.mk\nLT\nPreorder.toLT\nPartialOrder.toPreorder\nReal.partialOrder._proof_42\nReal.instDistribLattice._proof_55\nReal.instLE\nPreorder.toLE\nLE.mk\n_private.Mathlib.Data.Real.Basic.0.Real.le\nReal.partialOrder._proof_43\nReal.instDistribLattice._proof_56\nReal.partialOrder._proof_44\nIff\nReal.instDistribLattice._proof_57\n_private.Mathlib.Data.Real.Basic.0.Real.lt\nAnd\nNot\nReal.partialOrder._proof_45\nPartialOrder.le_antisymm\nZero\nZero.mk\nMulZeroClass.toZero\nNonUnitalNonAssocSemiring.toMulZeroClass\nMulZeroClass.mk\nAddMonoid.toZero\nAddCommMonoid.toAddMonoid\nNonUnitalNonAssocSemiring.toAddCommMonoid\nNonAssocSemiring.toNonUnitalNonAssocSemiring\nNonAssocSemiring.mk\nNonUnitalSemiring.toNonUnitalNonAssocSemiring\nSemiring.toNonUnitalSemiring\nCommSemiring.toSemiring\nRing.mk\nSemiring.mk\nNonUnitalSemiring.mk\nNonUnitalNonAssocSemiring.mk\nAddCommMonoid.mk\nAddMonoid.mk\n_private.Mathlib.Data.Real.Basic.0.Real.zero\nReal.wrapped._@.Mathlib.Data.Real.Basic._hyg.355\nZero.zero\nHDiv.mk\nDiv.div\nGroupWithZero.toDivInvMonoid\nDivInvMonoid.mk\nGroupWithZero.toDiv\nDivisionSemiring.toGroupWithZero\nGroupWithZero.mk\nDivisionSemiring.toDiv\nSemifield.toDiv\nField.toDiv\nDiv.mk\nIsOrderedAddMonoid\nReal.instAddCommMonoid\nAddCommMonoid\nNonUnitalNonAssocCommSemiring.toNonUnitalNonAssocSemiring\nNonUnitalNonAssocCommRing.toNonUnitalNonAssocCommSemiring\nNonUnitalNonAssocCommSemiring.mk\nAddMonoid\nAddCommGroup.toAddCommMonoid\nAddGroup\nAddGroup.mk\nSubNegMonoid\nNonUnitalNonAssocRing.toAddCommGroup\nAddCommGroup\nAddCommGroup.mk\nNonUnitalNonAssocCommRing.toNonUnitalNonAssocRing\nNonUnitalCommRing.toNonUnitalNonAssocCommRing\nNonUnitalNonAssocCommRing.mk\nNonUnitalRing.toNonUnitalNonAssocRing\nNonUnitalCommRing.toNonUnitalRing\nCommRing.toNonUnitalCommRing\nNonUnitalCommRing.mk\nNonUnitalRing.mk\nNonUnitalNonAssocRing.mk\nRing.toAddCommGroup\nSubNegMonoid.mk\nNonUnitalNonAssocSemiring\nNonUnitalSemiring\nReal.instRing\nRing.toNeg\nNeg\nRing.toSub\nSub\nCommRing.toNonUnitalCommRing._proof_26\nRing.sub_eq_add_neg\nRing.zsmul\nInt\nCommRing.toNonUnitalCommRing._proof_27\nRing.zsmul_zero'\nCommRing.toNonUnitalCommRing._proof_28\nRing.zsmul_succ'\nCommRing.toNonUnitalCommRing._proof_29\nRing.zsmul_neg'\nNeg.neg\nCommRing.toNonUnitalCommRing._proof_30\nRing.neg_add_cancel\nAddCommGroup.add_comm\nNatCast\nAddCommMonoidWithOne.mk\nAddMonoidWithOne.mk\nNonAssocSemiring.toNatCast\nSemiring.toNatCast\nHSub.mk\nSub.sub\nSub.mk\nAddGroupWithOne.toAddGroup\nAddMonoidWithOne.toAddMonoid\nAddGroupWithOne.toAddMonoidWithOne\nRing.toAddGroupWithOne\nAddGroupWithOne.mk\nAddGroupWithOne.toNeg\nAddGroupWithOne.toSub\nAddGroupWithOne.sub_eq_add_neg\nAddGroupWithOne.zsmul\nAddGroupWithOne.zsmul_zero'\nAddGroupWithOne.zsmul_succ'\nAddGroupWithOne.zsmul_neg'\nAddGroupWithOne.neg_add_cancel\nLattice\nSemilatticeSup\nMax.max\nLinearOrder.toMax\nSemilatticeSup.toMax\nMax.mk\nReal.instMax\n_private.Mathlib.Data.Real.Basic.0.Real.sup\nReal.wrapped._@.Mathlib.Data.Real.Basic._hyg.3258\nSubtype\nSubtype.mk\nSemilatticeSup.sup\nReal.instDistribLattice._proof_58\nle_max_left\nReal.instDistribLattice._proof_59\nle_max_right\nReal.instDistribLattice._proof_60\nmax_le\nMin.min\nLinearOrder.toMin\nSemilatticeInf.toMin\nMin.mk\nReal.instMin\n_private.Mathlib.Data.Real.Basic.0.Real.inf\nReal.wrapped._@.Mathlib.Data.Real.Basic._hyg.3482\nSemilatticeInf.inf\nLattice.inf\nReal.instDistribLattice._proof_61\nmin_le_left\nReal.instDistribLattice._proof_62\nmin_le_right\nReal.instDistribLattice._proof_63\nle_min\nAddZeroClass.mk\nAddSemigroup.toAdd\nAddMonoid.toAddSemigroup\nAddSemigroup.mk\n_private.Mathlib.Data.Real.Basic.0.Real.add"),
  (20, `RealAnalysisI.limitOfCauchy, #[`RealAnalysisI.boundedOfTail, `RealAnalysisI.monotoneConvergesIff], "4c65616e2e457870722f31020100034e617400020100045265616c00050201010101000161025f400953657175656e636573045f687967a80500000102010100024745026765010003030002010009696e73744c454e6174000304050000030607000103080902010100024c54026c740100030b0102010100045265616c06696e73744c5400030c0d020100036162730100030f0102010100045265616c076c6174746963650003101102010100045265616c0c696e737441646447726f75700003121302010100044853756204685375620300000003150103160103170102010008696e737448537562010003190102010100045265616c07696e737453756200031a1b03181c0004031e09031d1f0003032021031422030e2302010100054f664e6174056f664e61740100032501070103262702010100034f6e6508746f4f664e617431010003290102010100045265616c07696e73744f6e6500032a2b03282c03242d050201010101000161025f400953657175656e636573045f687967cb05000a2e050100016e00002f0201000645786973747301010003310102010100024c45026c65010003330102010100045265616c06696e73744c45000334350005033707031438033639033a09050100016e00003b040100014200013c03323d050100016800303e050100014e01003f05010001610101400501000175010241050201010101000161025f400953657175656e636573045f687967a209000001020100084d6f6e6f746f6e6502000003440003450102010100034e61740c696e73745072656f726465720003464702010100045265616c0c696e73745072656f7264657200034849034a070201000349666600020101000d5265616c416e616c79736973490b436f6e766572676573546f000002034d4e034f070401000161000150033251034c520201000842646441626f7665010003540103553502010100035365740572616e67650200010003570103580003590903565a03535b05010002686d004b5c050100017501435d050201010101000161025f400953657175656e636573045f687967eb0a000001020101000d5265616c416e616c79736973490e43617563687953657175656e6365000360070501000268630061520501000175015f62050101000d5265616c416e616c7973697349146d6f6e6f746f6e65436f6e766572676573496666005e63050101000d5265616c416e616c79736973490d626f756e6465644f665461696c004264", "Nat\nReal\nGE.ge\ninstLENat\nLT.lt\nReal.instLT\nabs\nReal.lattice\nReal.instAddGroup\nHSub.hSub\ninstHSub\nReal.instSub\nOfNat.ofNat\nOne.toOfNat1\nReal.instOne\nExists\nLE.le\nReal.instLE\nMonotone\nNat.instPreorder\nReal.instPreorder\nIff\nRealAnalysisI.ConvergesTo\nBddAbove\nSet.range\nRealAnalysisI.CauchySequence\nExists.casesOn\nzero_lt_one\nReal.instZero\nReal.partialOrder\nReal.instZeroLEOneClass\nNeZero.charZero_one\nAddGroupWithOne.toAddMonoidWithOne\nRing.toAddGroupWithOne\nReal.instRing\nIsStrictOrderedRing.toCharZero\nRing.toSemiring\nReal.instIsStrictOrderedRing\nle_rfl\nSet\nsetOf\nAnd\nEq\nInfSet.sInf\nReal.instInfSet\nletFun\nMembership.mem\nSet.instMembership\nExists.intro\nAnd.intro\nrfl\nBddBelow\nlowerBounds\nNeg.neg\nReal.instNeg\nAnd.casesOn\nEq.ndrec\nAnd.left\nPreorder.toLE\nPartialOrder.toPreorder\nSemilatticeInf.toPartialOrder\nLattice.toSemilatticeInf\nDistribLattice.toLattice\ninstDistribLatticeOfLinearOrder\nReal.linearOrder\nNegZeroClass.toNeg\nSubNegZeroMonoid.toNegZeroClass\nSubtractionMonoid.toSubNegZeroMonoid\nSubtractionCommMonoid.toSubtractionMonoid\nAddCommGroup.toDivisionAddCommMonoid\nReal.instAddCommGroup\nIff.mp\nAddCommGroup.toAddGroup\nabs_le\nReal.instIsOrderedAddMonoid\ncsInf_le\nConditionallyCompleteLinearOrder.toConditionallyCompleteLattice\nReal.instConditionallyCompleteLinearOrder\nle_csInf\nConditionallyCompleteLattice.toLattice\nLE.le.trans\nupperBounds\nAnd.right\nIff.mpr\nZero.toOfNat0\nHDiv.hDiv\ninstHDiv\nDivInvMonoid.toDiv\nReal.instDivInvMonoid\ninstOfNatAtLeastTwo\nAddMonoidWithOne.toNatCast\nAddCommMonoidWithOne.toAddMonoidWithOne\nNonAssocSemiring.toAddCommMonoidWithOne\nSemiring.toNonAssocSemiring\nDivisionSemiring.toSemiring\nSemifield.toDivisionSemiring\nField.toSemifield\nReal.field\ninstNatAtLeastTwo\ninstOfNatNat\nhalf_pos\nMax.max\nNat.instMax_mathlib\nNat.instLinearOrder\nSemilatticeSup.toMax\nLattice.toSemilatticeSup\nmax_le_iff\nReal.instNatCast\nSubNegMonoid.toSub\nAddGroup.toSubNegMonoid\nsub_le_comm\nIsOrderedAddMonoid.toAddLeftMono\nReal.instAddCommMonoid\nLT.lt.le\nPreorder.toLT\nabs_sub_lt_iff\nTrans.trans\ninstTransEq_1\nHAdd.hAdd\ninstHAdd\nReal.instAdd\ninstTransLeLt_mathlib\nabs_sub_le\nEq.mpr\nid\ncongrArg\nabs_of_nonneg\nNegZeroClass.toZero\nAddGroup.toSubtractionMonoid\nsub_nonneg\ncovariant_swap_add_of_covariant_add\nReal.instAddCommSemigroup\nEq.refl\nadd_lt_add_of_le_of_lt\nIsLeftCancelAdd.addLeftStrictMono_of_addLeftMono\nIsCancelAdd.toIsLeftCancelAdd\nIsOrderedCancelAddMonoid.toIsCancelAdd\nReal.instIsOrderedCancelAddMonoid\nadd_halves\nZeroLEOneClass.neZero.two\noutParam\nZeroLEOneClass\nLE\nPartialOrder.mk\nPreorder.mk\n_private.Mathlib.Data.Real.Basic.0.Real.le\nReal.wrapped._@.Mathlib.Data.Real.Basic._hyg.2713\nSubtype\nSubtype.mk\nLE.mk\nIsStrictOrderedRing\nReal.semiring\nSemiring\ninferInstance\nCommRing.toRing\nReal.commRing\nCommRing.mk\nRing.mk\nCommSemiring.toSemiring\nReal.instCommSemiring\nCommRing.toCommSemiring\nCommSemiring.mk\nCharZero\nAddMonoidWithOne\nAddCommMonoidWithOne.mk\nAddGroupWithOne.mk\nAddMonoidWithOne.mk\nNonAssocSemiring.toNatCast\nNatCast\nNonAssocSemiring.mk\nAddCommMonoid.toAddMonoid\nAddMonoid\nNonUnitalNonAssocSemiring.toAddCommMonoid\nNonAssocSemiring.toNonUnitalNonAssocSemiring\nNonUnitalSemiring.toNonUnitalNonAssocSemiring\nNonUnitalNonAssocSemiring\nNonUnitalNonAssocSemiring.mk\nAddCommMonoid\nSemiring.toNonUnitalSemiring\nNonAssocSemiring\nSemiring.mk\nOne\nautoParam\nNonUnitalSemiring.mk\nNonUnitalSemiring\nNonAssocSemiring.toOne\nNonAssocSemiring.natCast_zero\nSemiring.natCast_zero\nNatCast.natCast\nSemiring.toNatCast\nNonAssocSemiring.natCast_succ\nSemiring.natCast_succ\nNeZero\nAddZeroClass.toZero\nZero\nAddMonoid.toAddZeroClass\nAddZeroClass.mk\nAddMonoid.toZero\nAddMonoidWithOne.toAddMonoid\nAddCommMonoid.mk\nAddMonoid.mk\nOfNat.mk\nZero.zero\nZero.mk\nAddMonoidWithOne.toOne\nSemiring.toOne\nOne.one\nOne.mk\nLT.mk\nLinearOrder.toPartialOrder\nLinearOrder.mk\nMembership.mk\nSet.Mem\nIsOrderedAddMonoid\nNonUnitalNonAssocCommSemiring.toNonUnitalNonAssocSemiring\nNonUnitalNonAssocCommRing.toNonUnitalNonAssocCommSemiring\nNonUnitalNonAssocCommSemiring.mk\nAddCommGroup.toAddCommMonoid\nSubNegMonoid.toAddMonoid\nAddGroup\nAddGroup.mk\nSubNegMonoid\nNonUnitalNonAssocRing.toAddCommGroup\nAddCommGroup\nAddCommGroup.mk\nNonUnitalNonAssocCommRing.toNonUnitalNonAssocRing\nNonUnitalCommRing.toNonUnitalNonAssocCommRing\nNonUnitalNonAssocCommRing.mk\nNonUnitalRing.toNonUnitalNonAssocRing\nNonUnitalCommRing.toNonUnitalRing\nCommRing.toNonUnitalCommRing\nNonUnitalCommRing.mk\nNonUnitalRing.mk\nNonUnitalNonAssocRing.mk\nRing.toAddCommGroup\nSubNegMonoid.mk\nRing.toNeg\nNeg\nRing.toSub\nSub\nCommRing.toNonUnitalCommRing._proof_26\nRing.sub_eq_add_neg\nRing.zsmul\nInt\nCommRing.toNonUnitalCommRing._proof_27\nRing.zsmul_zero'\nCommRing.toNonUnitalCommRing._proof_28\nRing.zsmul_succ'\nCommRing.toNonUnitalCommRing._proof_29\nRing.zsmul_neg'\nCommRing.toNonUnitalCommRing._proof_30\nRing.neg_add_cancel\nAddCommGroup.add_comm\nPartialOrder\nSemilatticeInf.mk\nPreorder\nSemilatticeSup.toPartialOrder\nDistribLattice.mk\nLinearOrder.toLattice\nLattice.mk\nSemilatticeSup.mk\nLattice.toLinearOrder\nReal.instDistribLattice\nLT\nReal.partialOrder._proof_42\nReal.instDistribLattice._proof_55\nReal.partialOrder._proof_43\nReal.instDistribLattice._proof_56\nReal.partialOrder._proof_44\nReal.instDistribLattice._proof_57\nNot\nReal.partialOrder._proof_45\nPartialOrder.le_antisymm\nAddGroupWithOne.toAddGroup\nAddGroupWithOne.toNeg\nAddGroupWithOne.toSub\nAddGroupWithOne.sub_eq_add_neg\nAddGroupWithOne.zsmul\nAddGroupWithOne.zsmul_zero'\nAddGroupWithOne.zsmul_succ'\nAddGroupWithOne.zsmul_neg'\nAddGroupWithOne.neg_add_cancel\nLattice\nSemilatticeSup\nLinearOrder.toMax\nMax.mk\nReal.instMax\n_private.Mathlib.Data.Real.Basic.0.Real.sup\nReal.wrapped._@.Mathlib.Data.Real.Basic._hyg.3258\nSemilatticeSup.sup\nReal.instDistribLattice._proof_58\nle_max_left\nReal.instDistribLattice._proof_59\nle_max_right\nReal.instDistribLattice._proof_60\nmax_le\nMin.min\nLinearOrder.toMin\nSemilatticeInf.toMin\nMin.mk\nReal.instMin\n_private.Mathlib.Data.Real.Basic.0.Real.inf\nReal.wrapped._@.Mathlib.Data.Real.Basic._hyg.3482\nSemilatticeInf.inf\nLattice.inf\nReal.instDistribLattice._proof_61\nmin_le_left\nReal.instDistribLattice._proof_62\nmin_le_right\nReal.instDistribLattice._proof_63\nle_min\nNegZeroClass.mk\nSubNegMonoid.toNeg\nSubNegZeroMonoid.toSubNegMonoid\nSubNegZeroMonoid.mk\nSubtractionMonoid.toSubNegMonoid\nSubtractionCommMonoid.mk\nSubtractionMonoid.mk\nNeg.mk\nSet.Nonempty\nConditionallyCompleteLinearOrder.mk\nConditionallyCompleteLattice.mk\nConditionallyCompleteLattice.toInfSet\nInfSet.mk\nNat.AtLeastTwo\nHAdd.mk\nAdd.add\ninstAddNat\nAdd.mk\nNat.add\nDivisionSemiring.mk\nSemifield.toCommSemiring\nSemifield.mk\nField.toCommRing\nField.mk\n_private.Mathlib.Data.Real.Basic.0.Real.lt\nMulZeroClass.toZero\nNonUnitalNonAssocSemiring.toMulZeroClass\nMulZeroClass.mk\n_private.Mathlib.Data.Real.Basic.0.Real.zero\nHDiv.mk\nDiv.div\nGroupWithZero.toDivInvMonoid\nDivInvMonoid.mk\nGroupWithZero.toDiv\nDivisionSemiring.toGroupWithZero\nGroupWithZero.mk\nDivisionSemiring.toDiv\nSemifield.toDiv\nField.toDiv\nDiv.mk\nNat.instMax\nmaxOfLe\nite\nAddLeftMono\nAddZeroClass.toAdd\nAddSemigroup.toAdd\nAddMonoid.toAddSemigroup\nAddSemigroup.mk\nHSub.mk\nSub.sub\nSub.mk\nTrans\nReal.wrapped._@.Mathlib.Data.Real.Basic._hyg.2311\nAddCommMagma.toAdd\nAddCommSemigroup.toAddCommMagma\nAddCommMagma.mk\nAddCommSemigroup.toAddSemigroup\nAddCommMonoid.toAddCommSemigroup\nAddCommSemigroup.mk\nCovariantClass\nAddRightMono\nIsCancelAdd\nAdd\n_private.Mathlib.Data.Real.Basic.0.Real.add\nReal.wrapped._@.Mathlib.Data.Real.Basic._hyg.471\nAddLeftStrictMono\nDistrib.toAdd\nNonUnitalNonAssocSemiring.toDistrib\nDistrib.mk"),
  (21, `RealAnalysisI.monotoneSubsequence, #[], "4c65616e2e457870722f31020100034e617400020100045265616c00050201010101000161025f400953657175656e636573045f687967a20b00000102010006457869737473010100050201010101000161025f400953657175656e636573045f687967b00b00000003030402010003416e64000201000a5374726963744d6f6e6f02000003070003080002010100034e61740c696e73745072656f726465720003090a030b0a0000030c0d03060e020100024f7200020100084d6f6e6f746f6e6502000003110003120103130a02010100045265616c0c696e73745072656f7264657200031415020101000846756e6374696f6e04636f6d70030100010001000317000318000319010001031a1b031c0d03161d03101e02010008416e7469746f6e6502000003200003210103220a03231503241d031f25030f2604010002cf860004270305280501000175000229", "Nat\nReal\nExists\nAnd\nStrictMono\nNat.instPreorder\nOr\nMonotone\nReal.instPreorder\nFunction.comp\nAntitone\nGT.gt\ninstLTNat\nLE.le\nReal.instLE\ndite\nClassical.propDecidable\nClassical.choose\nletFun\nLT.lt\nClassical.choose_spec\nNat.iterate\nHAdd.hAdd\ninstHAdd\ninstAddNat\nOfNat.ofNat\ninstOfNatNat\nEq\nFunction.iterate_succ_apply'\nEq.mpr\nid\ncongrArg\nAnd.left\nExists.intro\nAnd.intro\nstrictMono_nat_of_lt_succ\nOr.inr\nantitone_nat_of_succ_le\nPreorder.toLE\nNat.succ\nAnd.right\nNot\nExists.casesOn\nEq.mp\nEq.trans\nMathlib.Tactic.PushNeg.not_forall_eq\nfunext\nMathlib.Tactic.PushNeg.not_exists_eq\nforall_congr\nMathlib.Tactic.PushNeg.not_and_eq\nSubtype\nSubtype.val\nReal.instLT\nSubtype.property\nPreorder.toLT\nPartialOrder.toPreorder\nLinearOrder.toPartialOrder\nReal.linearOrder\nMathlib.Tactic.PushNeg.not_implies_eq\nMathlib.Tactic.PushNeg.not_le_eq\nAnd.casesOn\nSubtype.mk\nLT.lt.trans\nNat.lt_succ_self\nOr.inl\nmonotone_nat_of_le_succ\nLT.lt.le\nLT.mk\noutParam\nHAdd.mk\nAdd.add\nAdd.mk\nNat.add\nNat.brecOn\nNat.rec\nOfNat.mk\nPProd.mk\nNat.add.match_1\nNat.casesOn\ninferInstance\nNat.instLinearOrder\nLinearOrder.mk\nPartialOrder.mk\nPreorder.mk\nLE.mk\nReal.partialOrder\n_private.Mathlib.Data.Real.Basic.0.Real.le\nLattice.toLinearOrder\nSemilatticeInf.toPartialOrder\nLattice.toSemilatticeInf\nSemilatticeInf.mk\nSemilatticeSup.toPartialOrder\nLattice.toSemilatticeSup\nReal.lattice\nDistribLattice.toLattice\nReal.instDistribLattice\nDistribLattice.mk\nLattice.mk\nSemilatticeSup.mk\nPProd\nClassical.indefiniteDescription\nClassical.choice\n_private.Mathlib.Data.Real.Basic.0.Real.lt"),
  (22, `RealAnalysisI.bolzanoWeierstrass, #[`RealAnalysisI.monotoneLimit, `RealAnalysisI.monotoneConvergesIff, `RealAnalysisI.monotoneSubsequence], "4c65616e2e457870722f31020100034e617400020100045265616c00050201010101000161025f400953657175656e636573045f687967f508000001020100084d6f6e6f746f6e6502000003030003040102010100034e61740c696e73745072656f726465720003050602010100045265616c0c696e73745072656f7264657200030708000003090a0201000842646441626f76650100030c0102010100045265616c06696e73744c4500030d0e02010100035365740572616e6765020001000310010311000001031213030f14020101000d5265616c416e616c79736973490b436f6e766572676573546f00000203161702010100065375705365740473537570010003190102010100045265616c0a696e737453757053657400031a1b031217031c1d03181e05010002686200151f05010002686d000b200501000175010221050201010101000161025f400953657175656e636573045f687967a20900000102010003496666000201000645786973747301010003250103180a0401000161000127032628032429032a1505010002686d000b2b050100017501232c050201010101000161025f400953657175656e636573045f687967a20b000001050201010101000161025f400953657175656e636573045f687967b00b00000003252f02010003416e64000201000a5374726963744d6f6e6f02000003320003330003340603350603360a033137020100024f7200020101000846756e6374696f6e04636f6d7003010001000100033a00033b00033c01033d13033e0a03093f03394002010008416e7469746f6e6502000003420003430103440603450803463f03414703384804010002cf86002f4903304a0501000175002e4b050201010101000161025f400953657175656e636573045f687967d30b00000102010100024c45026c650100034e01034f0e02010003616273010003510102010100045265616c076c6174746963650003525302010100045265616c0c696e737441646447726f75700003545503170a035657035058035913050100016e00005a040100014200015b03265c050201010101000161025f400953657175656e636573045f687967f60b00000003255e0336130331600003033d6203631303166403650a036166040100016100016703266804010002cf86005e69035f6a050100026862005d6b0501000175014d6c050101000d5265616c416e616c7973697349136d6f6e6f746f6e6553756273657175656e6365004c6d050101000d5265616c416e616c7973697349146d6f6e6f746f6e65436f6e766572676573496666002d6e050101000d5265616c416e616c79736973490d6d6f6e6f746f6e654c696d697400226f", "Nat\nReal\nMonotone\nNat.instPreorder\nReal.instPreorder\nBddAbove\nReal.instLE\nSet.range\nRealAnalysisI.ConvergesTo\nSupSet.sSup\nReal.instSupSet\nIff\nExists\nAnd\nStrictMono\nOr\nFunction.comp\nAntitone\nLE.le\nabs\nReal.lattice\nReal.instAddGroup\nExists.casesOn\nAnd.casesOn\nOr.casesOn\nletFun\nExists.intro\nMembership.mem\nSet\nSet.instMembership\nupperBounds\nEq\nEq.ndrec\nLE.le.trans\nPartialOrder.toPreorder\nSemilatticeInf.toPartialOrder\nLattice.toSemilatticeInf\nle_abs_self\nAnd.intro\nNeg.neg\nReal.instNeg\nPreorder.toLE\nneg_le_neg\nReal.instAddCommGroup\nReal.partialOrder\nReal.instIsOrderedAddMonoid\nNegZeroClass.toNeg\nSubNegZeroMonoid.toNegZeroClass\nSubtractionMonoid.toSubNegZeroMonoid\nAddGroup.toSubtractionMonoid\nneg_le_abs\nIff.mpr\nLT.lt\nReal.instLT\nOfNat.ofNat\nZero.toOfNat0\nReal.instZero\nGE.ge\ninstLENat\nHSub.hSub\ninstHSub\nReal.instSub\nTrans.trans\ninstTransEq\nEq.mpr\nid\ncongrArg\nneg_neg\nHasDistribNeg.toInvolutiveNeg\nDistrib.toMul\nNonUnitalNonAssocSemiring.toDistrib\nNonUnitalNonAssocRing.toNonUnitalNonAssocSemiring\nNonUnitalNonAssocCommRing.toNonUnitalNonAssocRing\nNonUnitalCommRing.toNonUnitalNonAssocCommRing\nCommRing.toNonUnitalCommRing\nReal.commRing\nNonUnitalNonAssocRing.toHasDistribNeg\nEq.refl\nSubNegMonoid.toSub\nSubtractionMonoid.toSubNegMonoid\nSubtractionCommMonoid.toSubtractionMonoid\nAddCommGroup.toDivisionAddCommMonoid\nneg_sub_neg\nAddGroup.toSubNegMonoid\nabs_sub_comm\noutParam\nMembership.mk\nSet.Mem\nsetOf\nLE.mk\nSemilatticeInf.mk\nSemilatticeSup.toPartialOrder\nLattice.toSemilatticeSup\ninferInstance\nDistribLattice.toLattice\nReal.instDistribLattice\nDistribLattice.mk\nLattice.mk\nSemilatticeSup.mk\nPartialOrder.mk\nPreorder.mk\n_private.Mathlib.Data.Real.Basic.0.Real.le\nSet.Nonempty\nIsOrderedAddMonoid\nReal.instAddCommMonoid\nAddCommMonoid\nNonUnitalNonAssocSemiring.toAddCommMonoid\nNonUnitalNonAssocCommSemiring.toNonUnitalNonAssocSemiring\nNonUnitalNonAssocCommRing.toNonUnitalNonAssocCommSemiring\nNonUnitalNonAssocCommSemiring.mk\nNonUnitalNonAssocSemiring.mk\nAddCommMonoid.mk\nAddMonoid\nAddCommGroup.toAddCommMonoid\nSubNegMonoid.toAddMonoid\nAddCommGroup.toAddGroup\nAddGroup\nAddGroup.mk\nSubNegMonoid\nNonUnitalNonAssocRing.toAddCommGroup\nAddCommGroup\nAddCommGroup.mk\nNonUnitalNonAssocCommRing.mk\nNonUnitalRing.toNonUnitalNonAssocRing\nNonUnitalCommRing.toNonUnitalRing\nNonUnitalCommRing.mk\nNonUnitalRing.mk\nNonUnitalNonAssocRing.mk\nRing.toAddCommGroup\nSubNegMonoid.mk\nAddCommMonoid.toAddMonoid\nNonUnitalSemiring.toNonUnitalNonAssocSemiring\nNonUnitalNonAssocSemiring\nSemiring.toNonUnitalSemiring\nNonUnitalSemiring\nNonUnitalSemiring.mk\nRing.toSemiring\nSemiring\nSemiring.mk\nCommRing.toRing\nReal.instRing\nRing\nRing.mk\nCommRing.mk\nRing.toNeg\nNeg\nRing.toSub\nSub\nCommRing.toNonUnitalCommRing._proof_26\nRing.sub_eq_add_neg\nHAdd.hAdd\ninstHAdd\nRing.zsmul\nInt\nCommRing.toNonUnitalCommRing._proof_27\nRing.zsmul_zero'\nCommRing.toNonUnitalCommRing._proof_28\nRing.zsmul_succ'\nCommRing.toNonUnitalCommRing._proof_29\nRing.zsmul_neg'\nCommRing.toNonUnitalCommRing._proof_30\nRing.neg_add_cancel\nAddCommGroup.add_comm\nNegZeroClass.mk\nSubNegMonoid.toNeg\nSubNegZeroMonoid.toSubNegMonoid\nSubNegZeroMonoid.mk\nSubtractionCommMonoid.mk\nSubtractionMonoid.mk\nNeg.mk\nAddGroupWithOne.toAddGroup\nAddGroupWithOne.toNeg\nRing.toAddGroupWithOne\nAddGroupWithOne.mk\nInvolutiveNeg.toNeg\nHasDistribNeg.mk\nInvolutiveNeg.mk\n_private.Mathlib.Data.Real.Basic.0.Real.neg\nHSub.mk\nSub.sub\nSub.mk\nHAdd.mk\nAdd.add\nReal.instAdd\nAdd.mk\n_private.Mathlib.Data.Real.Basic.0.Real.add\nAddGroupWithOne.toSub")
]

def hexExpr (e : Expr) : CommandElabM String := do
  let .ok (_, s) := (encode e).run {} | throwError "cannot encode statement"
  return s.bytes.foldl (fun str b =>
    (str.push (Nat.digitChar (b.toNat / 16))).push (Nat.digitChar (b.toNat % 16))) ""

set_option maxHeartbeats 200000000 in
run_cmd do
  if (← get).messages.hasErrors then return
  unless Lean.versionString == "4.19.0" do throwError "expected Lean 4.19.0"
  let some path ← IO.getEnv "LEMMA_OUTPUT" | throwError "set LEMMA_OUTPUT to a new private directory"
  let out := System.FilePath.mk path
  if path.isEmpty || (← out.pathExists) then throwError "choose a new output directory"
  let stage ← IO.getEnv "LEMMA_STAGE"
  let env ← getEnv
  unless env.mainModule == `Sequences do throwError "use --root pointing at the directory containing Sequences.lean"
  let some imported := env.importEnv? | throwError "missing imports"
  let mut base := imported
  for (n, ty, body) in #[
    (`RealAnalysisI.ConvergesTo, "4c65616e2e457870722f31020100034e617400020100045265616c00050201010101000161025f400953657175656e636573045f68796707000001010005010001610001030501000175000204", "4c65616e2e457870722f31020100034e617400020100045265616c00050201010101000161025f400953657175656e636573045f6879670700000102010100024c54026c74010003030102010100045265616c06696e73744c540003040502010100054f664e6174056f664e61740100030701070003080902010100045a65726f08746f4f664e6174300100030b0102010100045265616c08696e73745a65726f00030c0d030a0e03060f00000310110201000645786973747301010003130002010100024745026765010003150002010009696e73744c454e617400031617031811000103191a020100036162730100031c0102010100045265616c076c61747469636500031d1e02010100045265616c0c696e737441646447726f757000031f2002010100044853756204685375620300000003220103230103240102010008696e737448537562010003260102010100045265616c07696e7374537562000327280325290006032b1a032a2c0005032d2e03212f0306300004033132050201010101000161025f400953657175656e636573045f6879672e001b33050100016e000034040100014e000035031436050201010101000161025f400953657175656e636573045f6879671900123705010002ceb50001380401000161000139040100017500023a"),
    (`RealAnalysisI.CauchySequence, "4c65616e2e457870722f31020100034e617400020100045265616c00050201010101000161025f400953657175656e636573045f687967ef0900000101000501000175000203", "4c65616e2e457870722f31020100034e617400020100045265616c00050201010101000161025f400953657175656e636573045f687967ef0900000102010100024c54026c74010003030102010100045265616c06696e73744c540003040502010100054f664e6174056f664e61740100030701070003080902010100045a65726f08746f4f664e6174300100030b0102010100045265616c08696e73745a65726f00030c0d030a0e03060f00000310110201000645786973747301010003130002010100024745026765010003150002010009696e73744c454e617400031617031811000103191a000303191c020100036162730100031e0102010100045265616c076c61747469636500031f2002010100045265616c0c696e737441646447726f75700003212202010100044853756204685375620300000003240103250103260102010008696e737448537562010003280102010100045265616c07696e73745375620003292a03272b0007032d1c032c2e032d1a032f300323310306320006033334050201010101000161025f400953657175656e636573045f687967a90a001d35050100016e000036050201010101000161025f400953657175656e636573045f687967930a001b37050100016d000038040100014e00003903143a050201010101000161025f400953657175656e636573045f687967fe0900123b05010002ceb500013c040100017500023d")
  ] do
    let some (.defnInfo d) := env.find? n | throwError "missing definition {n}"
    unless (← hexExpr d.type) == ty && (← hexExpr d.value) == body do
      throwError "changed definition {n}"
    let .ok checked := base.addDeclCore 0 (.defnDecl d) none true | throwError "invalid definition {n}"
    base := checked
  let mut outputs := #[]
  for (i, n, citations, claim, imports) in stages do
    if stage.isSome && stage != some (toString i) then continue
    let some (.thmInfo th) := env.find? n | throwError "missing theorem {n}"
    unless th.levelParams.isEmpty do throwError "unexpected universe parameters for {n}"
    let mut value := th.value
    for arg in th.value.getUsedConstants do
      if th.name.isPrefixOf arg && (base.find? arg).isNone then
        let some (.thmInfo aux) := env.find? arg | throwError "invalid helper {arg}"
        unless (base.addDeclCore 0 (.thmDecl aux) none true).isOk do throwError "invalid helper {arg}"
        value := value.replace fun e =>
          if e.isConstOf arg then some (aux.value.instantiateLevelParams aux.levelParams e.constLevels!) else none
    let mut parents := #[]
    for p in citations do
      let some (.thmInfo parent) := env.find? p | throwError "missing parent {p}"
      unless value.getUsedConstants.contains p do throwError "{n} must cite {p}"
      parents := parents.push parent
    let checked := abstractParents { th with value } parents
    unless (← hexExpr checked.type) == claim do throwError "changed statement or premise for {n}"
    let mut minimal := (← mkEmptyEnvironment).toKernelEnv
    for key in imports.splitOn "\n" do
      let k := fromDotted key
      let some c := base.find? k | throwError "missing pinned import {k}"
      if c.isUnsafe || c.isPartial then throwError "unsafe import {k}"
      if let .axiomInfo _ := c then
        unless allowedAxioms.contains k do throwError "unexpected axiom {k}"
      minimal := Lean.Kernel.Environment.add minimal c
    match (Environment.ofKernelEnv minimal).addDeclCore 0 (.thmDecl checked) none true with
    | .ok _ => pure ()
    | .error (.unknownConstant _ k) => throwError "{n}: {k} is unavailable in this guest"
    | .error _ => throwError "{n}: proof failed in this guest's restricted environment"
    let .ok (_, s) := (encode checked.value).run {} | throwError "cannot encode {n}"
    let len := s.bytes.size
    unless len > 0 && len ≤ 16384 do throwError "proof exceeds 16384 bytes for {n}"
    let header := ByteArray.mk #[len.toUInt8, (len / 256).toUInt8, 0, 0]
    outputs := outputs.push (s!"term-{i}.in", header ++ s.bytes)
  if outputs.isEmpty then throwError "unsupported graph stage"
  IO.FS.createDir out
  for (file, bytes) in outputs do IO.FS.writeBinFile (out / file) bytes
  IO.println s!"Wrote {outputs.size} private proof input(s) to {out}."

end CourseReplay
