module

public import LaguerreGeneral.Internal.GeneratorChainRule
public import LaguerreGeneral.Internal.DirichletSecondOrder
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
open MvPolynomial

namespace LaguerreGeneral.Internal

/-- Polynomial substitution by the actual two-to-one weighted root. -/
noncomputable def twoOnePolynomialLift (w : Fin 2 → ℝ) (p : MvPolynomial (Fin 1) ℝ) :
    MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (RingHom.id ℝ))
    (fun _ : Fin 1 => MvPolynomial.C (w 0) * MvPolynomial.X 1 +
      MvPolynomial.C (w 1) * MvPolynomial.X 0) p

lemma eval_twoOnePolynomialLift (w x : Fin 2 → ℝ) (p : MvPolynomial (Fin 1) ℝ) :
    MvPolynomial.eval x (twoOnePolynomialLift w p) =
      MvPolynomial.eval (fun _ : Fin 1 => w 0 * x 1 + w 1 * x 0) p := by
  rw [twoOnePolynomialLift, eval_eval₂_substitution]
  simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]

lemma eval_twoOnePolynomialLift_comm (w x : Fin 2 → ℝ) (p : MvPolynomial (Fin 1) ℝ) :
    MvPolynomial.eval x (twoOnePolynomialLift w p) =
      MvPolynomial.eval w (twoOnePolynomialLift x p) := by
  rw [eval_twoOnePolynomialLift, eval_twoOnePolynomialLift]
  have h : (fun _ : Fin 1 => w 0 * x 1 + w 1 * x 0) =
      fun _ : Fin 1 => x 0 * w 1 + x 1 * w 0 := by
    funext i
    ring
  rw [h]

lemma pderiv_twoOnePolynomialLift (w : Fin 2 → ℝ) (p : MvPolynomial (Fin 1) ℝ) (i : Fin 2) :
    MvPolynomial.pderiv i (twoOnePolynomialLift w p) =
      MvPolynomial.C ((![w 1, w 0] : Fin 2 → ℝ) i) *
        twoOnePolynomialLift w (MvPolynomial.pderiv 0 p) := by
  rw [twoOnePolynomialLift, pderiv_eval₂_substitution]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  fin_cases i <;>
    simp [twoOnePolynomialLift]

lemma pderiv_pderiv_twoOnePolynomialLift (w : Fin 2 → ℝ) (p : MvPolynomial (Fin 1) ℝ) (i j : Fin 2) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j (twoOnePolynomialLift w p)) =
      MvPolynomial.C (((![w 1, w 0] : Fin 2 → ℝ) j) * ((![w 1, w 0] : Fin 2 → ℝ) i)) *
        twoOnePolynomialLift w (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 p)) := by
  rw [pderiv_twoOnePolynomialLift, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
    zero_mul, zero_add, pderiv_twoOnePolynomialLift, ← mul_assoc, ← map_mul]

lemma eval_weightPairDerivative_twoOnePolynomialLift (w x : Fin 2 → ℝ) (p : MvPolynomial (Fin 1) ℝ) :
    MvPolynomial.eval w (weightPairDerivative 1 0 1 (twoOnePolynomialLift x p)) =
      (x 1 - x 0) * MvPolynomial.eval w (twoOnePolynomialLift x (MvPolynomial.pderiv 0 p)) := by
  rw [weightPairDerivative, map_sub, pderiv_twoOnePolynomialLift, pderiv_twoOnePolynomialLift]
  simp only [map_mul, MvPolynomial.eval_C]
  norm_num
  ring

lemma eval_weightPairDerivative_sq_twoOnePolynomialLift (w x : Fin 2 → ℝ) (p : MvPolynomial (Fin 1) ℝ) :
    MvPolynomial.eval w (weightPairDerivative 1 0 1 (weightPairDerivative 1 0 1 (twoOnePolynomialLift x p))) =
      (x 1 - x 0) ^ 2 * MvPolynomial.eval w
        (twoOnePolynomialLift x (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 p))) := by
  simp only [weightPairDerivative, map_sub]
  rw [pderiv_pderiv_twoOnePolynomialLift, pderiv_pderiv_twoOnePolynomialLift,
    pderiv_pderiv_twoOnePolynomialLift, pderiv_pderiv_twoOnePolynomialLift]
  simp only [map_mul, MvPolynomial.eval_C]
  norm_num
  ring

lemma b1Expr_twoOnePolynomialLift (w x : Fin 2 → ℝ) (p : MvPolynomial (Fin 1) ℝ) :
    b1Expr 2 (fun z => MvPolynomial.eval z (twoOnePolynomialLift w p)) x =
      (w 0 + w 1) * MvPolynomial.eval x (twoOnePolynomialLift w (MvPolynomial.pderiv 0 p)) := by
  simp only [b1Expr, partialExpr_polynomial_eval, pderiv_twoOnePolynomialLift,
    map_mul, MvPolynomial.eval_C, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  norm_num
  ring

lemma b3Expr_twoOnePolynomialLift (w x : Fin 2 → ℝ) (p : MvPolynomial (Fin 1) ℝ) :
    b3Expr 2 (fun z => MvPolynomial.eval z (twoOnePolynomialLift w p)) x =
      (w 0 * x 1 + w 1 * x 0) *
        MvPolynomial.eval x (twoOnePolynomialLift w (MvPolynomial.pderiv 0 p)) := by
  simp only [b3Expr, partialExpr_polynomial_eval, pderiv_twoOnePolynomialLift,
    map_mul, MvPolynomial.eval_C, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  norm_num
  ring

lemma b2Expr_twoOnePolynomialLift (θ : ℝ) (w x : Fin 2 → ℝ) (p : MvPolynomial (Fin 1) ℝ) :
    b2Expr 2 θ (fun z => MvPolynomial.eval z (twoOnePolynomialLift w p)) x =
      (x 0 * w 1 ^ 2 + x 1 * w 0 ^ 2) *
          MvPolynomial.eval x (twoOnePolynomialLift w (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 p))) +
        2 * θ * ((x 0 * w 1 - x 1 * w 0) / (x 0 - x 1)) *
          MvPolynomial.eval x (twoOnePolynomialLift w (MvPolynomial.pderiv 0 p)) := by
  have h0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have h1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  simp only [b2Expr, partialExpr_partialExpr_polynomial_eval]
  simp only [pderiv_pderiv_twoOnePolynomialLift, map_mul, MvPolynomial.eval_C]
  simp only [partialExpr_polynomial_eval, pderiv_twoOnePolynomialLift, map_mul,
    MvPolynomial.eval_C, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  norm_num [h0, h1]
  rw [show x 1 - x 0 = -(x 0 - x 1) by ring]
  simp only [div_eq_mul_inv, inv_neg]
  ring

lemma jackDifferentialExpr_twoOnePolynomialLift (θ : ℝ) (w x : Fin 2 → ℝ) (p : MvPolynomial (Fin 1) ℝ) :
    jackDifferentialExpr 2 θ (fun z => MvPolynomial.eval z (twoOnePolynomialLift w p)) x =
      (x 0 ^ 2 * w 1 ^ 2 + x 1 ^ 2 * w 0 ^ 2) *
          MvPolynomial.eval x (twoOnePolynomialLift w (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 p))) +
        2 * θ * ((x 0 ^ 2 * w 1 - x 1 ^ 2 * w 0) / (x 0 - x 1)) *
          MvPolynomial.eval x (twoOnePolynomialLift w (MvPolynomial.pderiv 0 p)) := by
  have h0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have h1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  simp only [jackDifferentialExpr, partialExpr_partialExpr_polynomial_eval]
  simp only [pderiv_pderiv_twoOnePolynomialLift, map_mul, MvPolynomial.eval_C]
  simp only [partialExpr_polynomial_eval, pderiv_twoOnePolynomialLift, map_mul,
    MvPolynomial.eval_C, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  norm_num [h0, h1]
  rw [show x 1 - x 0 = -(x 0 - x 1) by ring]
  simp only [div_eq_mul_inv, inv_neg]
  ring

end LaguerreGeneral.Internal
