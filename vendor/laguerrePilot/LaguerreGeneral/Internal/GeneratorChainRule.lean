module

public import LaguerreGeneral.Internal.PolynomialChainRule
import Mathlib.Tactic

public section

open scoped BigOperators
open MvPolynomial

namespace LaguerreGeneral.Internal

/-- Finite rearrangement of the first and second chain-rule terms. -/
lemma finite_secondOrder_chain_expansion (n m : ℕ) (a b : Fin m → ℝ)
    (u v : Fin m → Fin n → ℝ) (r : Fin n → ℝ) (s : Fin n → Fin n → ℝ) :
    (∑ i : Fin m, a i * ((∑ k : Fin n, u i k * r k) +
      ∑ k : Fin n, ∑ l : Fin n, (v i k * v i l) * s k l)) +
      (∑ i : Fin m, b i * ∑ k : Fin n, v i k * r k) =
    (∑ k : Fin n, ((∑ i : Fin m, a i * u i k) + (∑ i : Fin m, b i * v i k)) * r k) +
      ∑ k : Fin n, ∑ l : Fin n, (∑ i : Fin m, a i * v i k * v i l) * s k l := by
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, add_mul, Finset.sum_mul]
  have h1 : (∑ i : Fin m, ∑ k : Fin n, a i * (u i k * r k)) =
      ∑ k : Fin n, ∑ i : Fin m, a i * u i k * r k := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro i _
    ring
  have h2 : (∑ i : Fin m, ∑ k : Fin n, ∑ l : Fin n, a i * (v i k * v i l * s k l)) =
      ∑ k : Fin n, ∑ l : Fin n, ∑ i : Fin m, a i * v i k * v i l * s k l := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro i _
    ring
  have h3 : (∑ i : Fin m, ∑ k : Fin n, b i * (v i k * r k)) =
      ∑ k : Fin n, ∑ i : Fin m, b i * v i k * r k := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h1, h2, h3]
  ring

/-- Chain rule for a diagonal second-order operator with arbitrary pointwise coefficients. -/
lemma polynomial_diagonal_operator_chain (n m : ℕ) (A : Fin n → MvPolynomial (Fin m) ℝ)
    (p : MvPolynomial (Fin n) ℝ) (x : Fin m → ℝ) (a b : Fin m → ℝ) :
    (∑ i : Fin m, a i * partialExpr m i (partialExpr m i
      (fun z => MvPolynomial.eval (fun k => MvPolynomial.eval z (A k)) p)) x) +
      (∑ i : Fin m, b i * partialExpr m i
        (fun z => MvPolynomial.eval (fun k => MvPolynomial.eval z (A k)) p) x) =
    (∑ k : Fin n,
      ((∑ i : Fin m, a i * MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv i (A k)))) +
        (∑ i : Fin m, b i * MvPolynomial.eval x (MvPolynomial.pderiv i (A k)))) *
          MvPolynomial.eval (fun k => MvPolynomial.eval x (A k)) (MvPolynomial.pderiv k p)) +
      ∑ k : Fin n, ∑ l : Fin n,
        (∑ i : Fin m, a i * MvPolynomial.eval x (MvPolynomial.pderiv i (A k)) *
          MvPolynomial.eval x (MvPolynomial.pderiv i (A l))) *
            MvPolynomial.eval (fun k => MvPolynomial.eval x (A k))
              (MvPolynomial.pderiv l (MvPolynomial.pderiv k p)) := by
  simp_rw [partialExpr_partialExpr_polynomial_substitution, partialExpr_polynomial_substitution]
  exact finite_secondOrder_chain_expansion n m a b _ _ _ _

/-- The source B2 operator obeys the exact substitution chain rule, at every tuple. -/
lemma b2Expr_polynomial_substitution (n m : ℕ) (θ : ℝ)
    (A : Fin n → MvPolynomial (Fin m) ℝ) (p : MvPolynomial (Fin n) ℝ) (x : Fin m → ℝ) :
    b2Expr m θ (fun z => MvPolynomial.eval (fun k => MvPolynomial.eval z (A k)) p) x =
      (∑ k : Fin n, b2Expr m θ (fun z => MvPolynomial.eval z (A k)) x *
        MvPolynomial.eval (fun k => MvPolynomial.eval x (A k)) (MvPolynomial.pderiv k p)) +
      ∑ k : Fin n, ∑ l : Fin n,
        (∑ i : Fin m, x i * MvPolynomial.eval x (MvPolynomial.pderiv i (A k)) *
          MvPolynomial.eval x (MvPolynomial.pderiv i (A l))) *
            MvPolynomial.eval (fun k => MvPolynomial.eval x (A k))
              (MvPolynomial.pderiv l (MvPolynomial.pderiv k p)) := by
  have h := polynomial_diagonal_operator_chain n m A p x x
    (fun i => 2 * θ * ∑ j ∈ Finset.univ.erase i, x i / (x i - x j))
  simpa only [b2Expr, partialExpr_partialExpr_polynomial_eval, partialExpr_polynomial_eval,
    Finset.mul_sum, Finset.sum_mul, mul_assoc] using h

/-- The literal Jack differential expression obeys the same second-order chain rule. -/
lemma jackDifferentialExpr_polynomial_substitution (n m : ℕ) (θ : ℝ)
    (A : Fin n → MvPolynomial (Fin m) ℝ) (p : MvPolynomial (Fin n) ℝ) (x : Fin m → ℝ) :
    jackDifferentialExpr m θ (fun z => MvPolynomial.eval (fun k => MvPolynomial.eval z (A k)) p) x =
      (∑ k : Fin n, jackDifferentialExpr m θ (fun z => MvPolynomial.eval z (A k)) x *
        MvPolynomial.eval (fun k => MvPolynomial.eval x (A k)) (MvPolynomial.pderiv k p)) +
      ∑ k : Fin n, ∑ l : Fin n,
        (∑ i : Fin m, x i ^ 2 * MvPolynomial.eval x (MvPolynomial.pderiv i (A k)) *
          MvPolynomial.eval x (MvPolynomial.pderiv i (A l))) *
            MvPolynomial.eval (fun k => MvPolynomial.eval x (A k))
              (MvPolynomial.pderiv l (MvPolynomial.pderiv k p)) := by
  have h := polynomial_diagonal_operator_chain n m A p x (fun i => x i ^ 2)
    (fun i => 2 * θ * ∑ j ∈ Finset.univ.erase i, x i ^ 2 / (x i - x j))
  simpa only [jackDifferentialExpr, partialExpr_partialExpr_polynomial_eval, partialExpr_polynomial_eval,
    Finset.mul_sum, Finset.sum_mul, mul_assoc] using h

end LaguerreGeneral.Internal
