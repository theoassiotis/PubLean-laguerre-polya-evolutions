module

public import LaguerreGeneral.Internal.PolynomialDiagonalValue
public import LaguerreGeneral.Internal.ComponentIntegrability
import Mathlib.Tactic

public section

open scoped BigOperators
open MvPolynomial MeasureTheory

namespace LaguerreGeneral.Internal

lemma polynomialDiagonalValue_add (n : ℕ) (a b : Fin n → ℝ)
    (p q : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    polynomialDiagonalValue n a b (p + q) x =
      polynomialDiagonalValue n a b p x + polynomialDiagonalValue n a b q x := by
  simp only [polynomialDiagonalValue, map_add, mul_add, Finset.sum_add_distrib]
  ring

lemma polynomialDiagonalValue_smul (n : ℕ) (a b : Fin n → ℝ) (c : ℝ)
    (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    polynomialDiagonalValue n a b (c • p) x = c * polynomialDiagonalValue n a b p x := by
  simp only [MvPolynomial.smul_eq_C_mul, MvPolynomial.pderiv_C_mul,
    polynomialDiagonalValue, map_mul, MvPolynomial.eval_C, mul_add, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

lemma laguerreGenerator_polynomial_diagonal (n : ℕ) (d θ : ℝ)
    (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    laguerreGeneratorExpr n d θ (fun y => MvPolynomial.eval y p) x =
      polynomialDiagonalValue n (fun i => 2 * x i)
        (fun i => 2 * θ * (d / 2 + ∑ j ∈ Finset.univ.erase i, 2 * x i / (x i - x j))) p x := by
  simp only [laguerreGeneratorExpr, polynomialDiagonalValue, partialExpr_partialExpr_polynomial_eval,
    partialExpr_polynomial_eval, Finset.mul_sum, mul_assoc]

lemma jacobiGenerator_polynomial_diagonal (n : ℕ) (a b θ : ℝ)
    (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    jacobiGeneratorExpr n a b θ (fun y => MvPolynomial.eval y p) x =
      polynomialDiagonalValue n (fun i => 2 * x i * (1 - x i))
        (fun i => 2 * θ * (a - (a + b) * x i +
          ∑ j ∈ Finset.univ.erase i, 2 * x i * (1 - x i) / (x i - x j))) p x := by
  simp only [jacobiGeneratorExpr, polynomialDiagonalValue, partialExpr_partialExpr_polynomial_eval,
    partialExpr_polynomial_eval, Finset.mul_sum, mul_assoc]

lemma laguerreGenerator_polynomial_add (n : ℕ) (d θ : ℝ)
    (p q : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    laguerreGeneratorExpr n d θ (fun y => MvPolynomial.eval y (p + q)) x =
      laguerreGeneratorExpr n d θ (fun y => MvPolynomial.eval y p) x +
        laguerreGeneratorExpr n d θ (fun y => MvPolynomial.eval y q) x := by
  simp only [laguerreGenerator_polynomial_diagonal, polynomialDiagonalValue_add]

lemma laguerreGenerator_polynomial_smul (n : ℕ) (d θ c : ℝ)
    (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    laguerreGeneratorExpr n d θ (fun y => MvPolynomial.eval y (c • p)) x =
      c * laguerreGeneratorExpr n d θ (fun y => MvPolynomial.eval y p) x := by
  simp only [laguerreGenerator_polynomial_diagonal, polynomialDiagonalValue_smul]

lemma jacobiGenerator_polynomial_add (n : ℕ) (a b θ : ℝ)
    (p q : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    jacobiGeneratorExpr n a b θ (fun y => MvPolynomial.eval y (p + q)) x =
      jacobiGeneratorExpr n a b θ (fun y => MvPolynomial.eval y p) x +
        jacobiGeneratorExpr n a b θ (fun y => MvPolynomial.eval y q) x := by
  simp only [jacobiGenerator_polynomial_diagonal, polynomialDiagonalValue_add]

lemma jacobiGenerator_polynomial_smul (n : ℕ) (a b θ c : ℝ)
    (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    jacobiGeneratorExpr n a b θ (fun y => MvPolynomial.eval y (c • p)) x =
      c * jacobiGeneratorExpr n a b θ (fun y => MvPolynomial.eval y p) x := by
  simp only [jacobiGenerator_polynomial_diagonal, polynomialDiagonalValue_smul]

lemma link_polynomial_add (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (p q : MvPolynomial (Fin n) ℝ) (x : Fin (n + 1) → ℝ) (hx : StrictMono x) :
    dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y (p + q)) x =
      dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y p) x +
        dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y q) x := by
  let := dixonAnderson_probability_of_pos n θ hθ x hx
  change (∫ y, MvPolynomial.eval y (p + q) ∂dixonAndersonMeasureExpr n θ x) = _
  simp only [map_add]
  exact integral_add (polynomial_integrable_of_finite n θ x p) (polynomial_integrable_of_finite n θ x q)

lemma link_polynomial_smul (n : ℕ) (θ c : ℝ)
    (p : MvPolynomial (Fin n) ℝ) (x : Fin (n + 1) → ℝ) :
    dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y (c • p)) x =
      c * dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y p) x := by
  change (∫ y, MvPolynomial.eval y (c • p) ∂dixonAndersonMeasureExpr n θ x) = _
  simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
  exact integral_const_mul c _

end LaguerreGeneral.Internal
