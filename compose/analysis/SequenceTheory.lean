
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
