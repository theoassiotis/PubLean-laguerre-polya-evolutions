module

public import LaguerreGeneral.Internal.PolynomialExpectation
public import LaguerreGeneral.Internal.PolynomialCalculus
import Mathlib.Tactic

public section

open MvPolynomial

namespace LaguerreGeneral.Internal

/-- Formal upper-coordinate differentiation commutes with actual integration
of the weight-polynomial coefficients. -/
lemma coefficientExpectation_pderiv (n : ℕ) (θ : ℝ) (hθ : 0 < θ) (i : Fin (n + 1))
    (P : MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) ℝ)) :
    coefficientExpectation n θ hθ (MvPolynomial.pderiv i P) =
      MvPolynomial.pderiv i (coefficientExpectation n θ hθ P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [MvPolynomial.pderiv_monomial, coefficientExpectation_monomial,
      coefficientExpectation_monomial, MvPolynomial.pderiv_monomial]
    congr 1
    rw [mul_comm c, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, mul_comm]
  | add P Q hP hQ => simp only [map_add, hP, hQ]

lemma coefficientExpectation_second_pderiv (n : ℕ) (θ : ℝ) (hθ : 0 < θ) (i j : Fin (n + 1))
    (P : MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) ℝ)) :
    coefficientExpectation n θ hθ (MvPolynomial.pderiv i (MvPolynomial.pderiv j P)) =
      MvPolynomial.pderiv i (MvPolynomial.pderiv j (coefficientExpectation n θ hθ P)) := by
  rw [coefficientExpectation_pderiv, coefficientExpectation_pderiv]

lemma partialExpr_eval_coefficientExpectation (n : ℕ) (θ : ℝ) (hθ : 0 < θ) (i : Fin (n + 1))
    (P : MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) ℝ)) (x : Fin (n + 1) → ℝ) :
    partialExpr (n + 1) i (fun y => MvPolynomial.eval y (coefficientExpectation n θ hθ P)) x =
      MvPolynomial.eval x (coefficientExpectation n θ hθ (MvPolynomial.pderiv i P)) := by
  rw [partialExpr_polynomial_eval, coefficientExpectation_pderiv]

end LaguerreGeneral.Internal
