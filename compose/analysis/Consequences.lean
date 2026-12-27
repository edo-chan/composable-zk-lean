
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
