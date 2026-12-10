module

public import GLNSpde.Finite.MatrixGLSpectralChartLogPrefixSDE
public import GLNSpde.Finite.LogSDEExponentiation

/-! Exact ordering and edge-drift adapters for comparison with the checked
increasing-log canonical particle realization. -/

@[expose] public section

open scoped BigOperators

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde

open Draft

/-- The logarithmic interaction commutes with simultaneous relabelling of
all particles, matching the source's decreasing-to-increasing reversal. -/
theorem spectralChart_glLogParticleDrift_comp_equiv (θ : ℝ) {n : ℕ} (z : Fin n → ℝ)
    (e : Fin n ≃ Fin n) (i : Fin n) :
    glLogParticleDrift θ (fun j => z (e j)) i = glLogParticleDrift θ z (e i) := by
  rw [← glFiniteDrift_exp_div θ (fun j => z (e j)) i,
    glFiniteDrift_comp_equiv θ (fun j => Real.exp (z j)) e i,
    glFiniteDrift_exp_div θ z (e i)]

/-- Common additive shifts disappear from the logarithmic interaction. -/
theorem spectralChart_glLogParticleDrift_sub_const (θ c : ℝ) {n : ℕ} (z : Fin n → ℝ) (i : Fin n) :
    glLogParticleDrift θ (fun j => z j-c) i = glLogParticleDrift θ z i := by
  simp only [glLogParticleDrift,sub_sub_sub_cancel_right]

/-- The source one-quarter time change and exponential edge factor remove
precisely the extra unscaled 2*n log drift. Coordinate reversal agrees with
the checked increasing-log realization. -/
theorem spectralChart_log_edge_drift (θ c : ℝ) {n : ℕ} (z : Fin n → ℝ) (i : Fin n) :
    (1/4:ℝ)*(4*glLogParticleDrift θ z i.rev+2*(n:ℝ))-(n:ℝ)/2 =
      glLogParticleDrift θ (fun j => z j.rev-c) i := by
  rw [spectralChart_glLogParticleDrift_sub_const θ c (fun j => z j.rev) i]
  have hr : glLogParticleDrift θ (fun j => z j.rev) i = glLogParticleDrift θ z i.rev :=
    spectralChart_glLogParticleDrift_comp_equiv θ z Fin.revPerm i
  rw [hr]
  ring

/-- Exact actual logarithmic Gram-generator adapter to the canonical
increasing-log drift after the paper's edge normalization. -/
theorem spectralChart_actual_log_edge_generator {n : ℕ} (θ c : ℝ) (M : ComplexMatrix n)
    (hs : Function.Injective (glMatrix_sortedGram M).1)
    (hp : ∀ i, 0 < (glMatrix_sortedGram M).1 i) (i : Fin n) :
    (1/4:ℝ)*glGramGenerator θ (fun z => Real.log (spectralChartEigenvalue i.rev z)) M-(n:ℝ)/2 =
      glLogParticleDrift θ (fun j => Real.log ((glMatrix_sortedGram M).1 j.rev)-c) i := by
  rw [glGramGenerator_spectralChartLogEigenvalue θ M hs hp i.rev]
  exact spectralChart_log_edge_drift θ c (fun j => Real.log ((glMatrix_sortedGram M).1 j)) i

end GLNSpde
