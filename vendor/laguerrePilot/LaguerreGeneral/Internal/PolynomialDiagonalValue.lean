module

public import LaguerreGeneral.Internal.GeneratorChainRule
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
open MvPolynomial

namespace LaguerreGeneral.Internal

/-- A finite diagonal differential expression on polynomial evaluations. -/
noncomputable def polynomialDiagonalValue (N : ℕ) (a b : Fin N → ℝ)
    (p : MvPolynomial (Fin N) ℝ) (x : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, a i * MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv i p))) +
    ∑ i : Fin N, b i * MvPolynomial.eval x (MvPolynomial.pderiv i p)

lemma polynomialDiagonalValue_eq_actual (N : ℕ) (a b : Fin N → ℝ)
    (p : MvPolynomial (Fin N) ℝ) (x : Fin N → ℝ) :
    polynomialDiagonalValue N a b p x =
      (∑ i : Fin N, a i * partialExpr N i (partialExpr N i (fun t => MvPolynomial.eval t p)) x) +
        ∑ i : Fin N, b i * partialExpr N i (fun t => MvPolynomial.eval t p) x := by
  simp only [polynomialDiagonalValue, partialExpr_partialExpr_polynomial_eval, partialExpr_polynomial_eval]

lemma polynomialDiagonalValue_substitution (n N : ℕ) (a b : Fin N → ℝ)
    (A : Fin n → MvPolynomial (Fin N) ℝ) (p : MvPolynomial (Fin n) ℝ) (x : Fin N → ℝ) :
    polynomialDiagonalValue N a b (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (RingHom.id ℝ)) A p) x =
      (∑ k : Fin n, polynomialDiagonalValue N a b (A k) x *
        MvPolynomial.eval (fun k => MvPolynomial.eval x (A k)) (MvPolynomial.pderiv k p)) +
      ∑ k : Fin n, ∑ l : Fin n,
        (∑ i : Fin N, a i * MvPolynomial.eval x (MvPolynomial.pderiv i (A k)) *
          MvPolynomial.eval x (MvPolynomial.pderiv i (A l))) *
            MvPolynomial.eval (fun k => MvPolynomial.eval x (A k))
              (MvPolynomial.pderiv l (MvPolynomial.pderiv k p)) := by
  have hF : (fun t => MvPolynomial.eval t
      (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (RingHom.id ℝ)) A p)) =
      fun t => MvPolynomial.eval (fun k => MvPolynomial.eval t (A k)) p := by
    funext t
    exact eval_eval₂_substitution n N A p t
  rw [polynomialDiagonalValue_eq_actual, hF]
  exact polynomial_diagonal_operator_chain n N A p x a b

lemma polynomialDiagonalValue_firstOrder_substitution (n N : ℕ) (b : Fin N → ℝ)
    (A : Fin n → MvPolynomial (Fin N) ℝ) (p : MvPolynomial (Fin n) ℝ) (x : Fin N → ℝ) :
    polynomialDiagonalValue N (fun _ => 0) b
        (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (RingHom.id ℝ)) A p) x =
      ∑ k : Fin n, polynomialDiagonalValue N (fun _ => 0) b (A k) x *
        MvPolynomial.eval (fun k => MvPolynomial.eval x (A k)) (MvPolynomial.pderiv k p) := by
  rw [polynomialDiagonalValue_substitution]
  simp only [zero_mul, Finset.sum_const_zero, add_zero]

lemma polynomialDiagonalValue_b1 (N : ℕ) (p : MvPolynomial (Fin N) ℝ) (x : Fin N → ℝ) :
    polynomialDiagonalValue N (fun _ => 0) (fun _ => 1) p x =
      b1Expr N (fun t => MvPolynomial.eval t p) x := by
  simp only [polynomialDiagonalValue, b1Expr, partialExpr_polynomial_eval,
    zero_mul, one_mul, Finset.sum_const_zero, zero_add]

lemma polynomialDiagonalValue_b2 (N : ℕ) (θ : ℝ) (p : MvPolynomial (Fin N) ℝ) (x : Fin N → ℝ) :
    polynomialDiagonalValue N x
        (fun i => 2 * θ * ∑ j ∈ Finset.univ.erase i, x i / (x i - x j)) p x =
      b2Expr N θ (fun t => MvPolynomial.eval t p) x := by
  simp only [polynomialDiagonalValue, b2Expr, partialExpr_partialExpr_polynomial_eval,
    partialExpr_polynomial_eval, Finset.mul_sum, Finset.sum_mul, mul_assoc]

lemma polynomialDiagonalValue_b3 (N : ℕ) (p : MvPolynomial (Fin N) ℝ) (x : Fin N → ℝ) :
    polynomialDiagonalValue N (fun _ => 0) x p x =
      b3Expr N (fun t => MvPolynomial.eval t p) x := by
  simp only [polynomialDiagonalValue, b3Expr, partialExpr_polynomial_eval,
    zero_mul, Finset.sum_const_zero, zero_add]

lemma polynomialDiagonalValue_jack (N : ℕ) (θ : ℝ) (p : MvPolynomial (Fin N) ℝ) (x : Fin N → ℝ) :
    polynomialDiagonalValue N (fun i => x i ^ 2)
        (fun i => 2 * θ * ∑ j ∈ Finset.univ.erase i, x i ^ 2 / (x i - x j)) p x =
      jackDifferentialExpr N θ (fun t => MvPolynomial.eval t p) x := by
  simp only [polynomialDiagonalValue, jackDifferentialExpr, partialExpr_partialExpr_polynomial_eval,
    partialExpr_polynomial_eval, Finset.mul_sum, Finset.sum_mul, mul_assoc]

lemma polynomialDiagonalValue_firstOrder_smul (N : ℕ) (c : ℝ) (b : Fin N → ℝ)
    (p : MvPolynomial (Fin N) ℝ) (x : Fin N → ℝ) :
    polynomialDiagonalValue N (fun _ => 0) (fun i => c * b i) p x =
      c * polynomialDiagonalValue N (fun _ => 0) b p x := by
  simp only [polynomialDiagonalValue, zero_mul, Finset.sum_const_zero, zero_add,
    Finset.mul_sum, mul_assoc]

lemma polynomialDiagonalValue_constant_drift (N : ℕ) (c : ℝ)
    (p : MvPolynomial (Fin N) ℝ) (x : Fin N → ℝ) :
    polynomialDiagonalValue N (fun _ => 0) (fun _ => c) p x =
      c * b1Expr N (fun t => MvPolynomial.eval t p) x := by
  simp only [polynomialDiagonalValue, b1Expr, partialExpr_polynomial_eval,
    zero_mul, Finset.sum_const_zero, zero_add, Finset.mul_sum]

end LaguerreGeneral.Internal
