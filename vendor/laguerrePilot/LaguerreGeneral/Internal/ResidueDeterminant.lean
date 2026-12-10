module

public import LaguerreGeneral.Internal.ResidueJacobian
public import LaguerreGeneral.Internal.NodalDeterminant
import Mathlib.Tactic

public section

open scoped BigOperators
open Polynomial Finset Matrix

namespace LaguerreGeneral.Internal

/-- Scaling the actual Jacobian rows recovers evaluation of the omitted-root polynomials. -/
lemma nodalEvaluationMatrix_eq_scaled_jacobian (n : ℕ) (x : Fin (n + 1) → ℝ)
    (hx : StrictMono x) (y : Fin n → ℝ) :
    nodalEvaluationMatrix n y (fun j => x j.castSucc) =
      Matrix.of (fun j i => -nodeDenominatorExpr n x j.castSucc * residueJacobianMatrix n x y j i) := by
  ext j i
  change (Lagrange.nodal (Finset.univ.erase i) y).eval (x j.castSucc) =
    -nodeDenominatorExpr n x j.castSucc *
      partialExpr n i (fun z => residueWeightExpr n x z j.castSucc) y
  rw [Lagrange.eval_nodal, partial_residueWeightExpr]
  field_simp [nodeDenominatorExpr_ne_zero n x hx j.castSucc]

/-- The exact absolute Jacobian factor in ordinary simplex coordinates. -/
lemma abs_det_residueJacobianMatrix (n : ℕ) (x : Fin (n + 1) → ℝ)
    (hx : StrictMono x) (y : Fin n → ℝ) (hy : y ∈ strictInterlacingSet n x) :
    |(residueJacobianMatrix n x y).det| =
      vandermondeFactor n y / vandermondeFactor (n + 1) x := by
  have hys : StrictMono y := by
    intro i j hij
    exact ((hy i).2.trans_le (hx.monotone (Fin.castSucc_lt_iff_succ_le.mp hij))).trans (hy j).1
  have hfirst : StrictMono (fun j : Fin n => x j.castSucc) := fun _ _ hij =>
    hx (Fin.castSucc_lt_castSucc_iff.mpr hij)
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => |M.det|)
    (nodalEvaluationMatrix_eq_scaled_jacobian n x hx y)
  rw [abs_det_nodalEvaluationMatrix n y _ hys hfirst, Matrix.det_mul_column,
    abs_mul] at h
  simp_rw [Finset.abs_prod, abs_neg] at h
  rw [prod_abs_nodeDenominatorExpr_castSucc n x hx] at h
  have hcancel : vandermondeFactor n y =
      vandermondeFactor (n + 1) x * |(residueJacobianMatrix n x y).det| := by
    apply mul_left_cancel₀ (vandermondeFactor_pos n _ hfirst).ne'
    exact h.trans (mul_assoc _ _ _)
  exact (eq_div_iff (vandermondeFactor_pos (n + 1) x hx).ne').mpr
    ((mul_comm _ _).trans hcancel.symm)

/-- The same exact factor for the genuine Fréchet derivative, ready for measure substitution. -/
lemma abs_det_residueChart_fderiv (n : ℕ) (x : Fin (n + 1) → ℝ)
    (hx : StrictMono x) (y : Fin n → ℝ) (hy : y ∈ strictInterlacingSet n x) :
    |(fderiv ℝ (residueChart n x) y).toLinearMap.det| =
      vandermondeFactor n y / vandermondeFactor (n + 1) x := by
  rw [← LinearMap.det_toMatrix', ← residueJacobianMatrix_eq_toMatrix]
  exact abs_det_residueJacobianMatrix n x hx y hy

end LaguerreGeneral.Internal
