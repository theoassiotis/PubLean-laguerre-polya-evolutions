module

public import LaguerreGeneral.Internal.PolynomialCoefficientEvaluation
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
open Polynomial

namespace LaguerreGeneral.Internal

/-- A source diagonal differential operator applied coefficientwise in an independent auxiliary variable. -/
noncomputable def diagonalCoefficientOperator (N : ℕ) (a b : Fin N → ℝ) (x : Fin N → ℝ)
    (P : Polynomial (MvPolynomial (Fin N) ℝ)) : Polynomial ℝ :=
  (∑ i : Fin N, Polynomial.C (a i) * Polynomial.map (MvPolynomial.eval x)
    (polynomialCoefficientDerivation (MvPolynomial.pderiv i)
      (polynomialCoefficientDerivation (MvPolynomial.pderiv i) P))) +
    ∑ i : Fin N, Polynomial.C (b i) * Polynomial.map (MvPolynomial.eval x)
      (polynomialCoefficientDerivation (MvPolynomial.pderiv i) P)

lemma eval_diagonalCoefficientOperator (N : ℕ) (a b : Fin N → ℝ) (x : Fin N → ℝ)
    (P : Polynomial (MvPolynomial (Fin N) ℝ)) (z : ℝ) :
    Polynomial.eval z (diagonalCoefficientOperator N a b x P) =
      (∑ i : Fin N, a i * partialExpr N i (partialExpr N i
        (fun t => Polynomial.eval z (Polynomial.map (MvPolynomial.eval t) P))) x) +
        ∑ i : Fin N, b i * partialExpr N i
          (fun t => Polynomial.eval z (Polynomial.map (MvPolynomial.eval t) P)) x := by
  simp only [diagonalCoefficientOperator, Polynomial.eval_add, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, secondPartialExpr_polynomial_state, partialExpr_polynomial_state]

lemma coeff_diagonalCoefficientOperator (N : ℕ) (a b : Fin N → ℝ) (x : Fin N → ℝ)
    (P : Polynomial (MvPolynomial (Fin N) ℝ)) (k : ℕ) :
    (diagonalCoefficientOperator N a b x P).coeff k =
      (∑ i : Fin N, a i * partialExpr N i (partialExpr N i
        (fun t => MvPolynomial.eval t (P.coeff k))) x) +
        ∑ i : Fin N, b i * partialExpr N i (fun t => MvPolynomial.eval t (P.coeff k)) x := by
  simp only [diagonalCoefficientOperator, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul, Polynomial.coeff_map, polynomialCoefficientDerivation_coeff,
    partialExpr_partialExpr_polynomial_eval, partialExpr_polynomial_eval]

noncomputable def powerSourceCoefficientOperator (N m : ℕ) (θ : ℝ) (x : Fin N → ℝ)
    (P : Polynomial (MvPolynomial (Fin N) ℝ)) : Polynomial ℝ :=
  diagonalCoefficientOperator N (fun i => x i ^ m)
    (fun i => 2 * θ * ∑ j ∈ Finset.univ.erase i, x i ^ m / (x i - x j)) x P

lemma eval_powerSourceCoefficientOperator_one (N : ℕ) (θ : ℝ) (x : Fin N → ℝ)
    (P : Polynomial (MvPolynomial (Fin N) ℝ)) (z : ℝ) :
    Polynomial.eval z (powerSourceCoefficientOperator N 1 θ x P) =
      b2Expr N θ (fun t => Polynomial.eval z (Polynomial.map (MvPolynomial.eval t) P)) x := by
  simp only [powerSourceCoefficientOperator, eval_diagonalCoefficientOperator, b2Expr, pow_one,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]

lemma eval_powerSourceCoefficientOperator_two (N : ℕ) (θ : ℝ) (x : Fin N → ℝ)
    (P : Polynomial (MvPolynomial (Fin N) ℝ)) (z : ℝ) :
    Polynomial.eval z (powerSourceCoefficientOperator N 2 θ x P) =
      jackDifferentialExpr N θ (fun t => Polynomial.eval z (Polynomial.map (MvPolynomial.eval t) P)) x := by
  simp only [powerSourceCoefficientOperator, eval_diagonalCoefficientOperator, jackDifferentialExpr,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]

lemma coeff_powerSourceCoefficientOperator_one (N : ℕ) (θ : ℝ) (x : Fin N → ℝ)
    (P : Polynomial (MvPolynomial (Fin N) ℝ)) (k : ℕ) :
    (powerSourceCoefficientOperator N 1 θ x P).coeff k =
      b2Expr N θ (fun t => MvPolynomial.eval t (P.coeff k)) x := by
  simp only [powerSourceCoefficientOperator, coeff_diagonalCoefficientOperator, b2Expr, pow_one,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]

lemma coeff_powerSourceCoefficientOperator_two (N : ℕ) (θ : ℝ) (x : Fin N → ℝ)
    (P : Polynomial (MvPolynomial (Fin N) ℝ)) (k : ℕ) :
    (powerSourceCoefficientOperator N 2 θ x P).coeff k =
      jackDifferentialExpr N θ (fun t => MvPolynomial.eval t (P.coeff k)) x := by
  simp only [powerSourceCoefficientOperator, coeff_diagonalCoefficientOperator, jackDifferentialExpr,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]

end LaguerreGeneral.Internal
