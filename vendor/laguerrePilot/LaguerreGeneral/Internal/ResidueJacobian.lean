module

public import LaguerreGeneral.Internal.ResidueDerivatives
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
open Polynomial Finset Matrix

namespace LaguerreGeneral.Internal

/-- The matrix of the actual lower-coordinate partial derivatives. -/
noncomputable def residueJacobianMatrix (n : ℕ) (x : Fin (n + 1) → ℝ)
    (y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun j i => partialExpr n i (fun z => residueChart n x z j) y

/-- The residue chart's partial Jacobian is nonsingular throughout strict interlacing.
The proof uses polynomial determination, rather than assuming a Cauchy determinant formula. -/
lemma residueJacobianMatrix_det_ne_zero (n : ℕ) (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (y : Fin n → ℝ) (hy : y ∈ strictInterlacingSet n x) :
    (residueJacobianMatrix n x y).det ≠ 0 := by
  cases n with
  | zero => simp only [Matrix.det_fin_zero, ne_eq, one_ne_zero, not_false_eq_true]
  | succ m =>
    let M := residueJacobianMatrix (m + 1) x y
    have hys : StrictMono y := by
      intro i j hij
      exact ((hy i).2.trans_le (hx.monotone (Fin.castSucc_lt_iff_succ_le.mp hij))).trans (hy j).1
    have hker (v : Fin (m + 1) → ℝ) (hv : M.mulVec v = 0) : v = 0 := by
      let P := residuePolynomial m y v
      have hdeg : P.degree < (Finset.univ : Finset (Fin (m + 1))).card := by
        apply lt_of_le_of_lt (Polynomial.degree_le_natDegree (p := P))
        simp only [Finset.card_univ, Fintype.card_fin]
        exact_mod_cast lt_of_le_of_lt (residuePolynomial_natDegree_le m y v) (Nat.lt_succ_self m)
      have heval (j : Fin (m + 1)) : P.eval (x j.castSucc) = 0 := by
        calc
          P.eval (x j.castSucc) = -nodeDenominatorExpr (m + 1) x j.castSucc * (M.mulVec v) j := by
            simp only [P, residuePolynomial, Polynomial.eval_finsetSum, Polynomial.eval_mul,
              Polynomial.eval_C, Lagrange.eval_nodal, Matrix.mulVec, dotProduct, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            change v i * (∏ k ∈ Finset.univ.erase i, (x j.castSucc - y k)) =
              -nodeDenominatorExpr (m + 1) x j.castSucc *
                (partialExpr (m + 1) i
                  (fun z => residueWeightExpr (m + 1) x z j.castSucc) y * v i)
            rw [partial_residueWeightExpr]
            field_simp [nodeDenominatorExpr_ne_zero (m + 1) x hx j.castSucc]
          _ = 0 := by rw [hv]; simp only [Pi.zero_apply, mul_zero]
      have hnodes : StrictMono (fun j : Fin (m + 1) => x j.castSucc) := by
        intro i j hij
        exact hx (Fin.castSucc_lt_castSucc_iff.mpr hij)
      have hP : P = 0 := Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ
        hnodes.injective.injOn hdeg (fun j _ => heval j)
      funext i
      have he := congrArg (fun q : Polynomial ℝ => q.eval (y i)) hP
      change (residuePolynomial m y v).eval (y i) = (0 : Polynomial ℝ).eval (y i) at he
      rw [residuePolynomial_eval_node, Polynomial.eval_zero] at he
      exact (mul_eq_zero.mp he).resolve_right (nodeDenominatorExpr_ne_zero m y hys i)
    change M.det ≠ 0
    apply (isUnit_iff_ne_zero).mp
    apply (Matrix.isUnit_iff_isUnit_det M).mp
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro v w hvw
    have hz : M.mulVec (v - w) = 0 := by rw [Matrix.mulVec_sub, hvw, sub_self]
    exact sub_eq_zero.mp (hker (v - w) hz)

/-- Ordinary coordinate partials agree with applying the Fréchet derivative to the coordinate vector. -/
lemma partialExpr_eq_fderiv_single (n : ℕ) (f : (Fin n → ℝ) → ℝ)
    (y : Fin n → ℝ) (hf : DifferentiableAt ℝ f y) (i : Fin n) :
    partialExpr n i f y = (fderiv ℝ f y) (Pi.single i 1) := by
  have hF : HasFDerivAt f (fderiv ℝ f y) (Function.update y i (y i)) := by
    simpa only [Function.update_eq_self] using hf.hasFDerivAt
  exact (hF.comp_hasDerivAt (y i) (hasDerivAt_update y i (y i))).deriv

/-- The partial Jacobian matrix is the standard matrix of the actual Fréchet derivative. -/
lemma residueJacobianMatrix_eq_toMatrix (n : ℕ) (x : Fin (n + 1) → ℝ)
    (y : Fin n → ℝ) :
    residueJacobianMatrix n x y = LinearMap.toMatrix' (fderiv ℝ (residueChart n x) y).toLinearMap := by
  ext j i
  rw [LinearMap.toMatrix'_apply]
  change partialExpr n i (fun z => residueChart n x z j) y =
    (fderiv ℝ (residueChart n x) y) (Pi.single i 1) j
  rw [partialExpr_eq_fderiv_single n _ y
    (differentiableAt_pi.mp ((differentiable_residueChart n x).differentiableAt) j)]
  rw [fderiv_apply ((differentiable_residueChart n x).differentiableAt) j]
  rfl

/-- The genuine derivative has nonzero determinant on the strict chamber. -/
lemma residueChart_fderiv_det_ne_zero (n : ℕ) (x : Fin (n + 1) → ℝ)
    (hx : StrictMono x) (y : Fin n → ℝ) (hy : y ∈ strictInterlacingSet n x) :
    (fderiv ℝ (residueChart n x) y).toLinearMap.det ≠ 0 := by
  rw [← LinearMap.det_toMatrix', ← residueJacobianMatrix_eq_toMatrix]
  exact residueJacobianMatrix_det_ne_zero n x hx y hy

end LaguerreGeneral.Internal
