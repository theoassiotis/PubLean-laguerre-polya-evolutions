module

public import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Tactic

/-! Genuine determinant differentiation for the local density-score argument.
No logarithm branch, density-gradient or invariant-measure claim is made. -/

@[expose] public section

open Matrix Filter
open scoped BigOperators Topology

namespace MatrixBougerol.MatrixDetDifferential

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def detMultilinear :
    ContinuousMultilinearMap ℂ (fun _ : n => n → ℂ) ℂ :=
  { Matrix.detRowAlternating.toMultilinearMap with
    cont := continuous_id.matrix_det }

noncomputable def detDifferential (A : Matrix n n ℂ) : Matrix n n ℂ →L[ℂ] ℂ :=
  detMultilinear.linearDeriv A

/-- Actual complex Fréchet derivative of the determinant. -/
theorem hasFDerivAt_det (A : Matrix n n ℂ) :
    HasFDerivAt (Matrix.det : Matrix n n ℂ → ℂ) (detDifferential A) A :=
  detMultilinear.hasFDerivAt A

set_option backward.isDefEq.respectTransparency false in
theorem detDifferential_apply (A H : Matrix n n ℂ) :
    detDifferential A H = ∑ i, (A.updateRow i (H i)).det := by
  change detMultilinear.linearDeriv A H = _
  rw [ContinuousMultilinearMap.linearDeriv_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Jacobi's formula at an actual invertible matrix, with the factor order
retained inside the trace. -/
theorem detDifferential_apply_of_isUnit (A H : Matrix n n ℂ) (hA : IsUnit A) :
    detDifferential A H = A.det * Matrix.trace (H * A⁻¹) := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hHA : H * A⁻¹ * A = H := Matrix.nonsing_inv_mul_cancel_right A H hdet
  rw [detDifferential_apply]
  have hrow i : H i = ∑ k, (H*A⁻¹) i k • A k := by
    ext j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply]
      using congrArg (fun M : Matrix n n ℂ => M i j) hHA.symm
  calc
    (∑ i, (A.updateRow i (H i)).det) = ∑ i, (H*A⁻¹) i i * A.det := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hrow i, Matrix.det_updateRow_sum]
      rfl
    _ = A.det * Matrix.trace (H*A⁻¹) := by
      simp only [Matrix.trace, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact mul_comm _ _

end MatrixBougerol.MatrixDetDifferential
