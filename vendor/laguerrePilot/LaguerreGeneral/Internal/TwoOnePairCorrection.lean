module

public import LaguerreGeneral.Internal.TwoOnePolynomialCalculus
import Mathlib.Tactic

public section

open scoped BigOperators
open MvPolynomial

namespace LaguerreGeneral.Internal

lemma b2Expr_one_polynomial (θ : ℝ) (p : MvPolynomial (Fin 1) ℝ) (y : Fin 1 → ℝ) :
    b2Expr 1 θ (fun z => MvPolynomial.eval z p) y =
      y 0 * MvPolynomial.eval y (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 p)) := by
  have h0 : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by decide
  simp only [b2Expr, partialExpr_partialExpr_polynomial_eval, Fin.sum_univ_succ,
    Fin.sum_univ_zero, add_zero]
  simp only [h0, Finset.sum_empty, zero_mul, mul_zero, add_zero]

lemma jackDifferentialExpr_one_polynomial (θ : ℝ) (p : MvPolynomial (Fin 1) ℝ) (y : Fin 1 → ℝ) :
    jackDifferentialExpr 1 θ (fun z => MvPolynomial.eval z p) y =
      y 0 ^ 2 * MvPolynomial.eval y (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 p)) := by
  have h0 : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by decide
  simp only [jackDifferentialExpr, partialExpr_partialExpr_polynomial_eval, Fin.sum_univ_succ,
    Fin.sum_univ_zero, add_zero]
  simp only [h0, Finset.sum_empty, zero_mul, mul_zero, add_zero]

/-- The exact weight-pair operator on an arbitrary polynomial of the weighted root. -/
lemma eval_pairSecondOrder_twoOnePolynomialLift (θ : ℝ) (w x : Fin 2 → ℝ)
    (p : MvPolynomial (Fin 1) ℝ) :
    MvPolynomial.eval w (dirichletPairSecondOrderPolynomial 1 θ 0 1 (twoOnePolynomialLift x p)) =
      w 0 * w 1 * (x 0 - x 1) ^ 2 *
          MvPolynomial.eval x (twoOnePolynomialLift w (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 p))) +
        θ * (x 0 - x 1) * (w 0 - w 1) *
          MvPolynomial.eval x (twoOnePolynomialLift w (MvPolynomial.pderiv 0 p)) := by
  rw [dirichletPairSecondOrderPolynomial]
  simp only [map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
  rw [eval_weightPairDerivative_sq_twoOnePolynomialLift, eval_weightPairDerivative_twoOnePolynomialLift]
  simp only [eval_twoOnePolynomialLift_comm x w]
  ring

/-- The shifted Jack-differential discrepancy is an exact pairwise weight divergence.
This pointwise identity needs no positivity or normalization of the weights. -/
lemma jackDifferential_twoOne_pair_correction (θ : ℝ) (w x : Fin 2 → ℝ)
    (hgap : x 0 - x 1 ≠ 0) (p : MvPolynomial (Fin 1) ℝ) :
    jackDifferentialExpr 2 θ (fun z => MvPolynomial.eval z (twoOnePolynomialLift w p)) x -
      jackDifferentialExpr 1 θ (fun z => MvPolynomial.eval z p)
        (fun _ : Fin 1 => w 0 * x 1 + w 1 * x 0) -
      2 * θ * b3Expr 2 (fun z => MvPolynomial.eval z (twoOnePolynomialLift w p)) x =
        -(2 * x 0 * x 1 / (x 0 - x 1) ^ 2) *
          MvPolynomial.eval w (dirichletPairSecondOrderPolynomial 1 θ 0 1 (twoOnePolynomialLift x p)) := by
  rw [jackDifferentialExpr_twoOnePolynomialLift, jackDifferentialExpr_one_polynomial,
    b3Expr_twoOnePolynomialLift, eval_pairSecondOrder_twoOnePolynomialLift]
  simp only [eval_twoOnePolynomialLift]
  field_simp [hgap]
  ring

/-- The shifted B2 discrepancy is the corresponding exact pairwise weight divergence. -/
lemma b2_twoOne_pair_correction (θ : ℝ) (w x : Fin 2 → ℝ)
    (hgap : x 0 - x 1 ≠ 0) (hw : w 0 + w 1 = 1) (p : MvPolynomial (Fin 1) ℝ) :
    b2Expr 2 θ (fun z => MvPolynomial.eval z (twoOnePolynomialLift w p)) x -
      b2Expr 1 θ (fun z => MvPolynomial.eval z p)
        (fun _ : Fin 1 => w 0 * x 1 + w 1 * x 0) -
      θ * b1Expr 2 (fun z => MvPolynomial.eval z (twoOnePolynomialLift w p)) x =
        -((x 0 + x 1) / (x 0 - x 1) ^ 2) *
          MvPolynomial.eval w (dirichletPairSecondOrderPolynomial 1 θ 0 1 (twoOnePolynomialLift x p)) := by
  rw [b2Expr_twoOnePolynomialLift, b2Expr_one_polynomial,
    b1Expr_twoOnePolynomialLift, eval_pairSecondOrder_twoOnePolynomialLift]
  simp only [eval_twoOnePolynomialLift]
  have hw1 : w 1 = 1 - w 0 := by linarith only [hw]
  rw [hw1]
  field_simp [hgap]
  ring

end LaguerreGeneral.Internal
