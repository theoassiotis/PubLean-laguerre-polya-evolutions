module

public import LaguerreGeneral.Internal.VandermondeProducts
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
open Polynomial Finset Matrix

namespace LaguerreGeneral.Internal

/-- Coefficients of the n polynomials obtained by omitting one lower root. -/
noncomputable def nodalCoefficientMatrix (n : ℕ) (y : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun k i => (Lagrange.nodal (Finset.univ.erase i) y).coeff k

/-- Evaluation of those same polynomials at an arbitrary n-tuple. -/
noncomputable def nodalEvaluationMatrix (n : ℕ) (y z : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun j i => (Lagrange.nodal (Finset.univ.erase i) y).eval (z j)

lemma nodalEvaluationMatrix_eq_mul (n : ℕ) (y z : Fin n → ℝ) :
    nodalEvaluationMatrix n y z = Matrix.vandermonde z * nodalCoefficientMatrix n y := by
  ext j i
  have hdeg : (Lagrange.nodal (Finset.univ.erase i) y).natDegree < n := by
    cases n with
    | zero => exact Fin.elim0 i
    | succ m => rw [nodal_erase_natDegree]; exact Nat.lt_succ_self m
  rw [nodalEvaluationMatrix, Polynomial.eval_eq_sum_range' hdeg,
    ← Fin.sum_univ_eq_sum_range]
  simp only [Matrix.mul_apply, Matrix.vandermonde_apply, nodalCoefficientMatrix]
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

lemma nodalEvaluationMatrix_self (n : ℕ) (y : Fin n → ℝ) :
    nodalEvaluationMatrix n y y =
      Matrix.diagonal (fun i => ∏ k ∈ Finset.univ.erase i, (y i - y k)) := by
  ext j i
  by_cases hji : j = i
  · subst j
    simp only [nodalEvaluationMatrix, Matrix.diagonal_apply_eq, Lagrange.eval_nodal]
  · rw [Matrix.diagonal_apply_ne _ hji]
    exact Lagrange.eval_nodal_at_node (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)

lemma abs_det_nodalCoefficientMatrix (n : ℕ) (y : Fin n → ℝ) (hy : StrictMono y) :
    |(nodalCoefficientMatrix n y).det| = vandermondeFactor n y := by
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => |M.det|)
    (nodalEvaluationMatrix_eq_mul n y y)
  rw [nodalEvaluationMatrix_self, Matrix.det_diagonal, Matrix.det_mul, abs_mul,
    det_vandermonde_eq_factor, abs_of_pos (vandermondeFactor_pos n y hy)] at h
  simp_rw [Finset.abs_prod] at h
  rw [prod_abs_nodal_eq_vandermonde_sq] at h
  have habs : (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j), |y j - y i|) =
      vandermondeFactor n y := by
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j hj
    exact abs_of_pos (sub_pos.mpr (hy (Finset.mem_filter.mp hj).2))
  rw [habs] at h
  apply mul_left_cancel₀ (vandermondeFactor_pos n y hy).ne'
  exact h.symm.trans (sq (vandermondeFactor n y))

lemma abs_det_nodalEvaluationMatrix (n : ℕ) (y z : Fin n → ℝ) (hy : StrictMono y)
    (hz : StrictMono z) :
    |(nodalEvaluationMatrix n y z).det| =
      vandermondeFactor n z * vandermondeFactor n y := by
  rw [nodalEvaluationMatrix_eq_mul, Matrix.det_mul, abs_mul,
    det_vandermonde_eq_factor, abs_of_pos (vandermondeFactor_pos n z hz),
    abs_det_nodalCoefficientMatrix n y hy]

end LaguerreGeneral.Internal
