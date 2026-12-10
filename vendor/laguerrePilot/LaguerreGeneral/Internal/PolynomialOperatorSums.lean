module

public import LaguerreGeneral.Internal.PolynomialCalculus
import Mathlib.Tactic

public section

open scoped BigOperators
open MvPolynomial

namespace LaguerreGeneral.Internal

lemma partialExpr_polynomial_weighted_sum (n m : ℕ) (w : Fin m → ℝ)
    (P : Fin m → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin n) :
    partialExpr n i (fun y => ∑ j : Fin m, w j * MvPolynomial.eval y (P j)) x =
      ∑ j : Fin m, w j * partialExpr n i (fun y => MvPolynomial.eval y (P j)) x := by
  have heq : (fun y => ∑ j : Fin m, w j * MvPolynomial.eval y (P j)) =
      fun y => MvPolynomial.eval y (∑ j : Fin m, MvPolynomial.C (w j) * P j) := by
    funext y
    simp only [map_sum, map_mul, MvPolynomial.eval_C]
  rw [heq, partialExpr_polynomial_eval]
  simp only [map_sum, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add,
    map_mul, MvPolynomial.eval_C, partialExpr_polynomial_eval]

lemma secondPartialExpr_polynomial_weighted_sum (n m : ℕ) (w : Fin m → ℝ)
    (P : Fin m → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin n) :
    partialExpr n i (partialExpr n i
      (fun y => ∑ j : Fin m, w j * MvPolynomial.eval y (P j))) x =
      ∑ j : Fin m, w j * partialExpr n i (partialExpr n i
        (fun y => MvPolynomial.eval y (P j))) x := by
  have heq : (fun y => ∑ j : Fin m, w j * MvPolynomial.eval y (P j)) =
      fun y => MvPolynomial.eval y (∑ j : Fin m, MvPolynomial.C (w j) * P j) := by
    funext y
    simp only [map_sum, map_mul, MvPolynomial.eval_C]
  rw [heq, partialExpr_partialExpr_polynomial_eval]
  simp only [map_sum, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add,
    map_mul, MvPolynomial.eval_C, partialExpr_partialExpr_polynomial_eval]

lemma finite_weighted_operator_sum (n m : ℕ) (a b : Fin n → ℝ) (w : Fin m → ℝ)
    (U V : Fin m → Fin n → ℝ) :
    (∑ i : Fin n, a i * ∑ j : Fin m, w j * U j i) +
      (∑ i : Fin n, b i * ∑ j : Fin m, w j * V j i) =
      ∑ j : Fin m, w j * ((∑ i : Fin n, a i * U j i) + ∑ i : Fin n, b i * V j i) := by
  simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => a i * (w j * U j i)),
    Finset.sum_comm (f := fun i j => b i * (w j * V j i))]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;>
    apply Finset.sum_congr rfl <;> intro i _ <;> ring

lemma polynomial_diagonal_operator_weighted_sum (n m : ℕ) (a b : Fin n → ℝ)
    (w : Fin m → ℝ) (P : Fin m → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    (∑ i : Fin n, a i * partialExpr n i (partialExpr n i
      (fun y => ∑ j : Fin m, w j * MvPolynomial.eval y (P j))) x) +
      (∑ i : Fin n, b i * partialExpr n i
        (fun y => ∑ j : Fin m, w j * MvPolynomial.eval y (P j)) x) =
      ∑ j : Fin m, w j *
        ((∑ i : Fin n, a i * partialExpr n i (partialExpr n i (fun y => MvPolynomial.eval y (P j))) x) +
          ∑ i : Fin n, b i * partialExpr n i (fun y => MvPolynomial.eval y (P j)) x) := by
  simp_rw [secondPartialExpr_polynomial_weighted_sum, partialExpr_polynomial_weighted_sum]
  exact finite_weighted_operator_sum n m a b w _ _

lemma b1Expr_polynomial_weighted_sum (n m : ℕ) (w : Fin m → ℝ)
    (P : Fin m → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    b1Expr n (fun y => ∑ j : Fin m, w j * MvPolynomial.eval y (P j)) x =
      ∑ j : Fin m, w j * b1Expr n (fun y => MvPolynomial.eval y (P j)) x := by
  simpa only [b1Expr, zero_mul, one_mul, Finset.sum_const_zero, zero_add] using
    polynomial_diagonal_operator_weighted_sum n m (fun _ => 0) (fun _ => 1) w P x

lemma b2Expr_polynomial_weighted_sum (n m : ℕ) (θ : ℝ) (w : Fin m → ℝ)
    (P : Fin m → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    b2Expr n θ (fun y => ∑ j : Fin m, w j * MvPolynomial.eval y (P j)) x =
      ∑ j : Fin m, w j * b2Expr n θ (fun y => MvPolynomial.eval y (P j)) x := by
  simpa only [b2Expr, Finset.mul_sum, Finset.sum_mul, mul_assoc] using
    polynomial_diagonal_operator_weighted_sum n m x
      (fun i => 2 * θ * ∑ j ∈ Finset.univ.erase i, x i / (x i - x j)) w P x

lemma b3Expr_polynomial_weighted_sum (n m : ℕ) (w : Fin m → ℝ)
    (P : Fin m → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    b3Expr n (fun y => ∑ j : Fin m, w j * MvPolynomial.eval y (P j)) x =
      ∑ j : Fin m, w j * b3Expr n (fun y => MvPolynomial.eval y (P j)) x := by
  simpa only [b3Expr, zero_mul, Finset.sum_const_zero, zero_add] using
    polynomial_diagonal_operator_weighted_sum n m (fun _ => 0) x w P x

lemma jackDifferentialExpr_polynomial_weighted_sum (n m : ℕ) (θ : ℝ) (w : Fin m → ℝ)
    (P : Fin m → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    jackDifferentialExpr n θ (fun y => ∑ j : Fin m, w j * MvPolynomial.eval y (P j)) x =
      ∑ j : Fin m, w j * jackDifferentialExpr n θ (fun y => MvPolynomial.eval y (P j)) x := by
  simpa only [jackDifferentialExpr, Finset.mul_sum, Finset.sum_mul, mul_assoc] using
    polynomial_diagonal_operator_weighted_sum n m (fun i => x i ^ 2)
      (fun i => 2 * θ * ∑ j ∈ Finset.univ.erase i, x i ^ 2 / (x i - x j)) w P x

end LaguerreGeneral.Internal
