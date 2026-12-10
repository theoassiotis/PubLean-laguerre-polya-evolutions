/- Reflection and normalization for the continuous-Hahn construction. -/
module

public import CauchyMoments.HahnRecurrence
import CauchyMoments.HahnDegree
import CauchyMoments.PolynomialUniqueness
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Reflection in k=-1 and evaluation at k=0

Reflection preserves the literal difference operator. Polynomial uniqueness
therefore gives parity with sign (-1)^n. Evaluation at k=-2 yields the exact
value at zero without requiring a separate hypergeometric summation theorem.
-/

public section
noncomputable section
open Polynomial
namespace CauchyMoments

/-- Reflection in k=-1 commutes with the Cauchy moment operator. -/
theorem differenceOperator_reflection (s : ℝ) (N : ℕ) (p : ℝ[X]) :
    differenceOperator s N (p.comp (-X-2)) = (differenceOperator s N p).comp (-X-2) := by
  apply Polynomial.funext
  intro x
  rw [differenceOperator_eval]
  simp only [eval_comp, eval_sub, eval_neg, eval_X, eval_ofNat]
  rw [differenceOperator_eval]
  rw [show -(x+1)-2 = -x-2-1 by ring,
    show -(x-1)-2 = -x-2+1 by ring]
  ring

private theorem natDegree_reflection_polynomial : (-X-2 : ℝ[X]).natDegree = 1 := by
  rw [show (-X-2 : ℝ[X]) = -(X+2) by ring, natDegree_neg]
  simpa only [map_ofNat] using natDegree_X_add_C (2 : ℝ)

private theorem leadingCoeff_reflection_polynomial : (-X-2 : ℝ[X]).leadingCoeff = -1 := by
  rw [show (-X-2 : ℝ[X]) = -(X+2) by ring, leadingCoeff_neg]
  have h : (X+2 : ℝ[X]).leadingCoeff = 1 := by
    simpa only [map_ofNat] using leadingCoeff_X_add_C (2 : ℝ)
  rw [h]

/-- The terminating series has the reflection symmetry required by Theorem 1.1. -/
theorem hahnSeries_reflection (s : ℝ) (hs : 0 < s) (n : ℕ) :
    (hahnSeries s hs n).comp (-X-2) = C ((-1:ℝ)^n) * hahnSeries s hs n := by
  apply eq_of_differenceOperator_eq_zero_of_leadingCoeff_eq s (n+1) _ _ hs (Nat.succ_pos _)
  · rw [differenceOperator_reflection, differenceOperator_hahnSeries, zero_comp]
  · rw [differenceOperator_C_mul, differenceOperator_hahnSeries, mul_zero]
  · rw [leadingCoeff_comp (by rw [natDegree_reflection_polynomial]; norm_num),
      leadingCoeff_reflection_polynomial, natDegree_hahnSeries,
      leadingCoeff_mul, leadingCoeff_C]
    ring

/-- The series normalization at k=0 follows from reflection and its value at -2. -/
theorem hahnSeries_eval_zero (s : ℝ) (hs : 0 < s) (n : ℕ) :
    (hahnSeries s hs n).eval 0 = (-1:ℝ)^n := by
  have h := congrArg (fun p : ℝ[X] => p.eval (-2)) (hahnSeries_reflection s hs n)
  simpa only [eval_comp, eval_sub, eval_neg, eval_X, eval_ofNat, neg_neg, sub_self,
    eval_mul, eval_C, hahnSeries_eval_neg_two, mul_one] using h

/-- The full real Hahn normalization has the same reflection sign. -/
theorem realHahnPolynomial_reflection (s : ℝ) (hs : 0 < s) (n : ℕ) :
    (realHahnPolynomial s hs n).comp (-X-2) =
      C ((-1:ℝ)^n) * realHahnPolynomial s hs n := by
  rw [realHahnPolynomial, mul_comp, C_comp, hahnSeries_reflection]
  ring

theorem realHahnPolynomial_eval_zero (s : ℝ) (hs : 0 < s) (n : ℕ) :
    (realHahnPolynomial s hs n).eval 0 = (-1:ℝ)^n * hahnScale s hs n := by
  rw [realHahnPolynomial, eval_mul, eval_C, hahnSeries_eval_zero]
  ring

theorem realHahnPolynomial_eval_zero_ne_zero (s : ℝ) (hs : 0 < s) (n : ℕ) :
    (realHahnPolynomial s hs n).eval 0 ≠ 0 := by
  rw [realHahnPolynomial_eval_zero]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (ne_of_gt (hahnScale_pos s hs n))

theorem realHahnPolynomial_eval_reflection (s : ℝ) (hs : 0 < s) (n : ℕ) (k : ℝ) :
    (realHahnPolynomial s hs n).eval (-k-2) =
      (-1:ℝ)^n * (realHahnPolynomial s hs n).eval k := by
  have h := congrArg (fun p : ℝ[X] => p.eval k) (realHahnPolynomial_reflection s hs n)
  simpa only [eval_comp, eval_sub, eval_neg, eval_X, eval_ofNat, eval_mul, eval_C] using h

end CauchyMoments
end
