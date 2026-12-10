/- Canonical continuous-Hahn identification for polynomial solutions of equation (35). -/
module

public import CauchyMoments.HahnDegree
public import CauchyMoments.HahnRecurrence
public import CauchyMoments.HahnReflection
public import CauchyMoments.PolynomialUniqueness
public import CauchyMoments.IntervalRecurrence
import Mathlib.Tactic.Ring

/-!
# Canonical identification of polynomial solutions

The explicit finite Hahn series is a nonzero solution, normalized to one at
k=-2. Polynomial uniqueness then fixes every solution's scalar from its value
at -2. Reflection supplies the source normalization at k=0. All denominator
nonvanishing and recurrence facts about the constructed family are proved
inside the implementation, not assumed by these identification theorems.

This is an algebraic identification theorem for polynomial solutions. No
random-matrix moment is introduced or assumed to equal this polynomial.
-/

public section
noncomputable section
open Polynomial
namespace CauchyMoments

theorem eq_C_eval_neg_two_mul_hahnSeries
    (s : ℝ) (hs : 0 < s) (n : ℕ) (p : ℝ[X])
    (hp : differenceOperator s (n + 1) p = 0) :
    p = C (p.eval (-2)) * hahnSeries s hs n := by
  obtain ⟨c, hc⟩ := exists_eq_smul_of_differenceOperator_eq_zero s (n+1)
    p (hahnSeries s hs n) hs (Nat.succ_pos n) hp
    (differenceOperator_hahnSeries s hs n) (hahnSeries_ne_zero s hs n)
  have he := congrArg (fun q : ℝ[X] => q.eval (-2)) hc
  simp only [smul_eq_C_mul, eval_mul, eval_C, hahnSeries_eval_neg_two, mul_one] at he
  rw [he]
  simpa only [smul_eq_C_mul] using hc

theorem eq_C_eval_neg_two_div_scale_mul_realHahnPolynomial
    (s : ℝ) (hs : 0 < s) (n : ℕ) (p : ℝ[X])
    (hp : differenceOperator s (n + 1) p = 0) :
    p = C (p.eval (-2) / hahnScale s hs n) * realHahnPolynomial s hs n := by
  rw [realHahnPolynomial, ← mul_assoc, ← C_mul,
    div_mul_cancel₀ _ (ne_of_gt (hahnScale_pos s hs n))]
  exact eq_C_eval_neg_two_mul_hahnSeries s hs n p hp

theorem eq_realHahnPolynomial_of_recurrence_of_eval_neg_two
    (s : ℝ) (hs : 0 < s) (n : ℕ) (p : ℝ[X])
    (hp : differenceOperator s (n+1) p = 0)
    (he : p.eval (-2) = hahnScale s hs n) :
    p = realHahnPolynomial s hs n := by
  rw [eq_C_eval_neg_two_div_scale_mul_realHahnPolynomial s hs n p hp,
    he, div_self (ne_of_gt (hahnScale_pos s hs n)), C_1, one_mul]

theorem existsUnique_hahnSeries_normalized_at_neg_two
    (s : ℝ) (hs : 0 < s) (n : ℕ) :
    ∃! p : ℝ[X], differenceOperator s (n+1) p = 0 ∧ p.eval (-2) = 1 := by
  refine ⟨hahnSeries s hs n,
    ⟨differenceOperator_hahnSeries s hs n, hahnSeries_eval_neg_two s hs n⟩, ?_⟩
  intro p hp
  rw [eq_C_eval_neg_two_mul_hahnSeries s hs n p hp.1, hp.2, C_1, one_mul]

theorem existsUnique_realHahnPolynomial_normalized_at_neg_two
    (s : ℝ) (hs : 0 < s) (n : ℕ) :
    ∃! p : ℝ[X], differenceOperator s (n+1) p = 0 ∧
      p.eval (-2) = hahnScale s hs n := by
  refine ⟨realHahnPolynomial s hs n,
    ⟨differenceOperator_realHahnPolynomial s hs n, realHahnPolynomial_eval_neg_two s hs n⟩, ?_⟩
  intro p hp
  exact eq_realHahnPolynomial_of_recurrence_of_eval_neg_two s hs n p hp.1 hp.2

theorem eq_C_eval_zero_mul_hahnSeries
    (s : ℝ) (hs : 0 < s) (n : ℕ) (p : ℝ[X])
    (hp : differenceOperator s (n+1) p = 0) :
    p = C (((-1 : ℝ)^n) * p.eval 0) * hahnSeries s hs n := by
  have hc := eq_C_eval_neg_two_mul_hahnSeries s hs n p hp
  have he := congrArg (fun q : ℝ[X] => q.eval 0) hc
  simp only [eval_mul, eval_C, hahnSeries_eval_zero] at he
  have hsign : (-1 : ℝ)^n * (-1 : ℝ)^n = 1 := by
    rw [← mul_pow]
    simp only [neg_mul_neg, one_mul, one_pow]
  have hscalar : ((-1 : ℝ)^n) * p.eval 0 = p.eval (-2) := by
    calc
      ((-1 : ℝ)^n) * p.eval 0 =
          (((-1 : ℝ)^n) * (-1 : ℝ)^n) * p.eval (-2) := by rw [he]; ring
      _ = p.eval (-2) := by rw [hsign, one_mul]
  rw [hscalar]
  exact hc

theorem eq_C_eval_zero_div_mul_realHahnPolynomial
    (s : ℝ) (hs : 0 < s) (n : ℕ) (p : ℝ[X])
    (hp : differenceOperator s (n+1) p = 0) :
    p = C (p.eval 0 / (realHahnPolynomial s hs n).eval 0) *
      realHahnPolynomial s hs n := by
  have hc := eq_C_eval_neg_two_div_scale_mul_realHahnPolynomial s hs n p hp
  have he := congrArg (fun q : ℝ[X] => q.eval 0) hc
  simp only [eval_mul, eval_C] at he
  have hquot : p.eval 0 / (realHahnPolynomial s hs n).eval 0 =
      p.eval (-2) / hahnScale s hs n :=
    (div_eq_iff (realHahnPolynomial_eval_zero_ne_zero s hs n)).mpr he
  rw [hquot]
  exact hc

theorem eq_realHahnPolynomial_of_recurrence_of_eval_zero
    (s : ℝ) (hs : 0 < s) (n : ℕ) (p : ℝ[X])
    (hp : differenceOperator s (n+1) p = 0)
    (he : p.eval 0 = (realHahnPolynomial s hs n).eval 0) :
    p = realHahnPolynomial s hs n := by
  rw [eq_C_eval_zero_div_mul_realHahnPolynomial s hs n p hp,
    he, div_self (realHahnPolynomial_eval_zero_ne_zero s hs n), C_1, one_mul]

theorem existsUnique_realHahnPolynomial_normalized_at_zero
    (s : ℝ) (hs : 0 < s) (n : ℕ) :
    ∃! p : ℝ[X], differenceOperator s (n+1) p = 0 ∧
      p.eval 0 = (-1 : ℝ)^n * hahnScale s hs n := by
  refine ⟨realHahnPolynomial s hs n,
    ⟨differenceOperator_realHahnPolynomial s hs n, realHahnPolynomial_eval_zero s hs n⟩, ?_⟩
  intro p hp
  apply eq_realHahnPolynomial_of_recurrence_of_eval_zero s hs n p hp.1
  rw [hp.2, realHahnPolynomial_eval_zero]

theorem eq_C_eval_zero_div_mul_realHahnPolynomial_of_recurrence_on_Ioo
    (s : ℝ) (hs : 0 < s) (n : ℕ) (p : ℝ[X])
    {a b : ℝ} (hab : a < b)
    (hp : ∀ x ∈ Set.Ioo a b,
      (2 * x + 4) * (2 * s + 2 * x + 3) * p.eval (x + 1) +
        2 * x * (2 * x + 1 - 2 * s) * p.eval (x - 1) =
      2 * (2 * ((n+1 : ℕ) : ℝ) * (((n+1 : ℕ) : ℝ) + 2 * s) +
        (2 * x + 2) ^ 2) * p.eval x) :
    p = C (p.eval 0 / (realHahnPolynomial s hs n).eval 0) *
      realHahnPolynomial s hs n := by
  exact eq_C_eval_zero_div_mul_realHahnPolynomial s hs n p
    (differenceOperator_eq_zero_of_recurrence_on_Ioo s (n+1) p hab hp)

end CauchyMoments
end
