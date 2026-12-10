module

public import LaguerreGeneral.Internal.PolynomialOperatorSums
import Mathlib.Tactic

public section

namespace LaguerreGeneral.Internal

lemma b1Expr_polynomial_const_mul (n : ℕ) (c : ℝ) (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    b1Expr n (fun y => c * MvPolynomial.eval y p) x =
      c * b1Expr n (fun y => MvPolynomial.eval y p) x := by
  simpa only [Fin.sum_univ_one] using
    b1Expr_polynomial_weighted_sum n 1 (fun _ => c) (fun _ => p) x

lemma b2Expr_polynomial_const_mul (n : ℕ) (θ c : ℝ) (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    b2Expr n θ (fun y => c * MvPolynomial.eval y p) x =
      c * b2Expr n θ (fun y => MvPolynomial.eval y p) x := by
  simpa only [Fin.sum_univ_one] using
    b2Expr_polynomial_weighted_sum n 1 θ (fun _ => c) (fun _ => p) x

lemma b3Expr_polynomial_const_mul (n : ℕ) (c : ℝ) (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    b3Expr n (fun y => c * MvPolynomial.eval y p) x =
      c * b3Expr n (fun y => MvPolynomial.eval y p) x := by
  simpa only [Fin.sum_univ_one] using
    b3Expr_polynomial_weighted_sum n 1 (fun _ => c) (fun _ => p) x

lemma jackDifferentialExpr_polynomial_const_mul (n : ℕ) (θ c : ℝ)
    (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    jackDifferentialExpr n θ (fun y => c * MvPolynomial.eval y p) x =
      c * jackDifferentialExpr n θ (fun y => MvPolynomial.eval y p) x := by
  simpa only [Fin.sum_univ_one] using
    jackDifferentialExpr_polynomial_weighted_sum n 1 θ (fun _ => c) (fun _ => p) x

end LaguerreGeneral.Internal
