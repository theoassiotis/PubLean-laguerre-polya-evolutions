module

public import GLNSpde.Finite.MatrixGLSpectralChartSmooth
public import MatrixBougerol.MatrixDetDifferential

/-! Determinant differentials at singular diagonal characteristic matrices.
The adjugate formula is valid at the simple root itself; no inverse of the
singular characteristic matrix is used. -/

@[expose] public section

open Filter Set Matrix
open scoped BigOperators Topology ContDiff
open MatrixBougerol.MatrixDetDifferential

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde

open Draft

/-- The determinant differential equals the adjugate contraction at every
matrix, including singular characteristic matrices. -/
theorem spectralChart_detDifferential_adjugate {n : ℕ} (A H : ComplexMatrix n) :
    detDifferential A H = Matrix.trace (H * Matrix.adjugate A) := by
  rw [detDifferential_apply]
  have hrow (i : Fin n) : H i = ∑ k, H i k • Pi.single k (1 : ℂ) := by
    ext k
    simp [Pi.single_apply]
  have hs (i : Fin n) : (A.updateRow i (H i)).det =
      ∑ k, H i k * Matrix.adjugate A k i := by
    conv_lhs => rw [hrow i]
    change Matrix.detRowAlternating.toMultilinearMap (Function.update A i (∑ k, H i k • Pi.single k (1 : ℂ))) = _
    rw [MultilinearMap.map_update_sum]
    apply Finset.sum_congr rfl
    intro k _
    change (A.updateRow i (H i k • Pi.single k (1 : ℂ))).det = _
    rw [Matrix.det_updateRow_smul, ← Matrix.adjugate_apply]
  simp_rw [hs]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]

/-- At a diagonal characteristic matrix with zero i-th diagonal entry,
only the i-th diagonal differential survives. -/
theorem spectralChart_detDifferential_diagonal_root {n : ℕ} (d : Fin n → ℂ)
    (i : Fin n) (hi : d i = 0) (H : ComplexMatrix n) :
    detDifferential (Matrix.diagonal d) H = H i i * ∏ j ∈ Finset.univ.erase i, d j := by
  rw [spectralChart_detDifferential_adjugate, Matrix.adjugate_diagonal]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  apply Finset.sum_eq_single i
  · intro j _ hji
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩) hi, mul_zero]
  · simp

/-- The singular characteristic determinant at a simple real diagonal root
has exactly the nonzero real cofactor expected by scalar perturbation theory. -/
theorem spectralChart_detDifferential_characteristic {n : ℕ} (x : Fin n → ℝ)
    (i : Fin n) (H : ComplexMatrix n) :
    detDifferential (Matrix.diagonal fun j => ((x i-x j : ℝ) : ℂ)) H =
      H i i * (∏ j ∈ Finset.univ.erase i, (x i-x j : ℝ) : ℂ) := by
  rw [spectralChart_detDifferential_diagonal_root _ i (by simp)]

end GLNSpde
