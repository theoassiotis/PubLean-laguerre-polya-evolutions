/- Continuous-Hahn difference equation for arXiv:2009.04752v2. -/
module

public import CauchyMoments.HahnDefinitions
public import CauchyMoments.DifferenceOperator
import CauchyMoments.PolynomialUniqueness
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Difference equation for the terminating continuous-Hahn series

The rising-factorial basis makes the operator bidiagonal. The consecutive
series coefficients cancel the lowering terms; the remaining top diagonal
coefficient is zero. No hypergeometric identity is assumed as an input.
-/

public section
noncomputable section
open Polynomial
namespace CauchyMoments

private theorem rising_eval (j : ℕ) (x : ℝ) :
    (risingBasis j).eval x = (ascPochhammer ℝ j).eval (x+2) := by
  simp only [risingBasis, eval_comp, eval_add, eval_X, eval_ofNat]

private theorem poch_left_eval (j : ℕ) (x : ℝ) :
    (ascPochhammer ℝ (j+1)).eval x = x * (ascPochhammer ℝ j).eval (x+1) := by
  rw [ascPochhammer_succ_left]
  simp only [eval_mul, eval_X, eval_comp, eval_add, eval_one]

private theorem rising_succ_eval (j : ℕ) (x : ℝ) :
    (risingBasis (j+1)).eval x = (risingBasis j).eval x * (x+(j:ℝ)+2) := by
  rw [rising_eval, ascPochhammer_succ_eval, rising_eval]
  congr 1
  ring

private theorem rising_succ_eval_sub_one (j : ℕ) (x : ℝ) :
    (risingBasis (j+1)).eval (x-1) = (x+1) * (risingBasis j).eval x := by
  rw [rising_eval, show x-1+2=x+1 by ring, poch_left_eval, rising_eval]
  rw [show x+1+1=x+2 by ring]

private theorem rising_succ_eval_add_one_mul (j : ℕ) (x : ℝ) :
    (x+2) * (risingBasis (j+1)).eval (x+1) =
      (risingBasis j).eval x * (x+(j:ℝ)+2) * (x+(j:ℝ)+3) := by
  rw [rising_eval, show x+1+2=x+2+1 by ring, ← poch_left_eval,
    show j+1+1=(j+1)+1 by omega, ascPochhammer_succ_eval,
    ascPochhammer_succ_eval, rising_eval]
  push_cast
  ring

/-- The difference operator is bidiagonal on the shifted rising-factorial basis. -/
theorem differenceOperator_risingBasis_succ (s : ℝ) (N j : ℕ) :
    differenceOperator s N (risingBasis (j+1)) =
      C (4*((j:ℝ)+2-(N:ℝ))*((j:ℝ)+(N:ℝ)+2*s+2)) * risingBasis (j+1) -
      C (4*((j:ℝ)+1)*((j:ℝ)+2)*((j:ℝ)+s+3/2)) * risingBasis j := by
  apply Polynomial.funext
  intro x
  rw [differenceOperator_eval]
  simp only [eval_sub, eval_mul, eval_C]
  calc
    (2*x+4)*(2*s+2*x+3)*(risingBasis (j+1)).eval (x+1) +
      2*x*(2*x+1-2*s)*(risingBasis (j+1)).eval (x-1) -
      2*(2*(N:ℝ)*((N:ℝ)+2*s)+(2*x+2)^2)*(risingBasis (j+1)).eval x =
      2*(2*s+2*x+3)*((x+2)*(risingBasis (j+1)).eval (x+1)) +
      2*x*(2*x+1-2*s)*(risingBasis (j+1)).eval (x-1) -
      2*(2*(N:ℝ)*((N:ℝ)+2*s)+(2*x+2)^2)*(risingBasis (j+1)).eval x := by ring
    _ = _ := by
      rw [rising_succ_eval_add_one_mul, rising_succ_eval_sub_one, rising_succ_eval]
      ring

/-- Consecutive coefficients satisfy the exact cancellation identity. -/
theorem hahnCoefficient_step (s : ℝ) (hs : 0 < s) (n j : ℕ) :
    4*((j:ℝ)-(n:ℝ))*((j:ℝ)+(n:ℝ)+2*s+2) * hahnCoefficient s hs n j =
    4*((j:ℝ)+1)*((j:ℝ)+2)*((j:ℝ)+s+3/2) * hahnCoefficient s hs n (j+1) := by
  have hA : (ascPochhammer ℝ j).eval 2 ≠ 0 := ne_of_gt (ascPochhammer_pos j 2 (by norm_num))
  have hB : (ascPochhammer ℝ j).eval (s+3/2) ≠ 0 :=
    ne_of_gt (ascPochhammer_pos j (s+3/2) (by linarith))
  have hF : (j.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hj1 : (j:ℝ)+1 ≠ 0 := by positivity
  have hj2 : (j:ℝ)+2 ≠ 0 := by positivity
  have hs3 : (j:ℝ)+s+3/2 ≠ 0 := by positivity
  simp only [hahnCoefficient, ascPochhammer_succ_eval, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

private theorem differenceOperator_risingBasis_zero (s : ℝ) (n : ℕ) :
    differenceOperator s (n+1) (risingBasis 0) =
      C (4*(0-(n:ℝ))*(0+(n:ℝ)+2*s+2)) * risingBasis 0 := by
  simp only [risingBasis, ascPochhammer_zero, one_comp, differenceOperator,
    mul_one, Nat.cast_add, Nat.cast_one, map_mul, map_add, map_ofNat, map_one, map_neg,
    zero_add, zero_sub]
  ring

private theorem hahnSeries_partial_sum (s : ℝ) (hs : 0 < s) (n m : ℕ) :
    differenceOperator s (n+1)
      (∑ j ∈ Finset.range (m+1), C (hahnCoefficient s hs n j) * risingBasis j) =
      C (4*((m:ℝ)-(n:ℝ))*((m:ℝ)+(n:ℝ)+2*s+2) * hahnCoefficient s hs n m) *
        risingBasis m := by
  induction m with
  | zero =>
    have hzero : hahnCoefficient s hs n 0 = 1 := by simp [hahnCoefficient]
    simpa only [Nat.zero_add, Finset.sum_range_one, hzero, C_1, one_mul,
      Nat.cast_zero, mul_one] using differenceOperator_risingBasis_zero s n
  | succ m ih =>
    rw [Finset.sum_range_succ, differenceOperator_add, differenceOperator_C_mul, ih,
      differenceOperator_risingBasis_succ]
    have hc := hahnCoefficient_step s hs n m
    calc
      _ = C (4*((m:ℝ)-(n:ℝ))*((m:ℝ)+(n:ℝ)+2*s+2) * hahnCoefficient s hs n m -
            4*((m:ℝ)+1)*((m:ℝ)+2)*((m:ℝ)+s+3/2) * hahnCoefficient s hs n (m+1)) *
            risingBasis m +
          C (4*(((m+1:ℕ):ℝ)-(n:ℝ))*(((m+1:ℕ):ℝ)+(n:ℝ)+2*s+2) *
            hahnCoefficient s hs n (m+1)) * risingBasis (m+1) := by
        simp only [map_sub, map_mul, map_add, map_ofNat, map_one, Nat.cast_add, Nat.cast_one]
        ring
      _ = _ := by rw [hc, sub_self, C_0, zero_mul, zero_add]

/-- The explicit finite hypergeometric series solves equation (35). -/
theorem differenceOperator_hahnSeries (s : ℝ) (hs : 0 < s) (n : ℕ) :
    differenceOperator s (n+1) (hahnSeries s hs n) = 0 := by
  rw [hahnSeries, hahnSeries_partial_sum]
  simp only [sub_self, mul_zero, zero_mul, C_0]

/-- Multiplying by the source normalization preserves the equation. -/
theorem differenceOperator_realHahnPolynomial (s : ℝ) (hs : 0 < s) (n : ℕ) :
    differenceOperator s (n+1) (realHahnPolynomial s hs n) = 0 := by
  rw [realHahnPolynomial, differenceOperator_C_mul, differenceOperator_hahnSeries, mul_zero]

/-- The constructed polynomial satisfies the literal pointwise recurrence (35). -/
theorem realHahnPolynomial_recurrence (s : ℝ) (hs : 0 < s) (n : ℕ) (k : ℝ) :
    (2*k+4)*(2*s+2*k+3)*(realHahnPolynomial s hs n).eval (k+1) +
      2*k*(2*k+1-2*s)*(realHahnPolynomial s hs n).eval (k-1) =
    2*(2*((n+1:ℕ):ℝ)*(((n+1:ℕ):ℝ)+2*s)+(2*k+2)^2)*
      (realHahnPolynomial s hs n).eval k := by
  have h := congrArg (fun p : ℝ[X] => p.eval k)
    (differenceOperator_realHahnPolynomial s hs n)
  rw [differenceOperator_eval, eval_zero] at h
  exact sub_eq_zero.mp h

end CauchyMoments
end
