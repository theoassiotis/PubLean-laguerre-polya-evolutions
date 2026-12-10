/- Degree and normalization of the finite continuous-Hahn construction. -/
module

public import CauchyMoments.HahnDefinitions
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Degree and normalization of the finite Hahn polynomial

The series has value one at k=-2. Its highest-degree coefficient is the
nonzero final hypergeometric coefficient. Scaling gives exactly the leading
coefficient from the continuous-Hahn normalization in equation (7).
-/

public section
noncomputable section
open Polynomial
namespace CauchyMoments

theorem monic_risingBasis (j : ℕ) : (risingBasis j).Monic := by
  simpa only [risingBasis, map_ofNat] using (monic_ascPochhammer ℝ j).comp_X_add_C (2 : ℝ)

theorem natDegree_risingBasis (j : ℕ) : (risingBasis j).natDegree = j := by
  simp only [risingBasis, natDegree_comp, ascPochhammer_natDegree]
  have hdeg : (X + 2 : ℝ[X]).natDegree = 1 := by
    simpa only [map_ofNat] using natDegree_X_add_C (2 : ℝ)
  rw [hdeg, mul_one]

theorem hahnCoefficient_zero (s : ℝ) (hs : 0 < s) (n : ℕ) :
    hahnCoefficient s hs n 0 = 1 := by
  simp only [hahnCoefficient, ascPochhammer_zero, eval_one, Nat.factorial_zero,
    Nat.cast_one, mul_one, div_one]

theorem risingBasis_eval_neg_two (j : ℕ) :
    (risingBasis j).eval (-2) = if j = 0 then 1 else 0 := by
  simp only [risingBasis, eval_comp, eval_add, eval_X, eval_ofNat, neg_add_cancel,
    ascPochhammer_eval_zero]

theorem hahnSeries_eval_neg_two (s : ℝ) (hs : 0 < s) (n : ℕ) :
    (hahnSeries s hs n).eval (-2) = 1 := by
  rw [hahnSeries, eval_finsetSum, Finset.sum_eq_single 0]
  · simp only [eval_mul, eval_C, risingBasis_eval_neg_two, ite_true, mul_one,
      hahnCoefficient_zero]
  · intro j hj hj0
    simp only [eval_mul, eval_C, risingBasis_eval_neg_two, ite_eq_right hj0, mul_zero]
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.zero_lt_succ _))).elim

theorem hahnSeries_ne_zero (s : ℝ) (hs : 0 < s) (n : ℕ) :
    hahnSeries s hs n ≠ 0 := by
  intro h
  have he := hahnSeries_eval_neg_two s hs n
  rw [h, eval_zero] at he
  exact zero_ne_one he

theorem ascPochhammer_eval_neg_nat_self (n : ℕ) :
    (ascPochhammer ℝ n).eval (-(n : ℝ)) = (-1 : ℝ)^n * (n.factorial : ℝ) := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer,
    descPochhammer_eval_eq_descFactorial, Nat.descFactorial_self]

theorem hahnCoefficient_self_ne_zero (s : ℝ) (hs : 0 < s) (n : ℕ) :
    hahnCoefficient s hs n n ≠ 0 := by
  apply div_ne_zero
  · apply mul_ne_zero
    · rw [ascPochhammer_eval_neg_nat_self]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast Nat.factorial_ne_zero n)
    · exact ne_of_gt (ascPochhammer_pos n ((n : ℝ) + 2*s+2) (by positivity))
  · exact hahnCoefficient_denominator_ne_zero s hs n

theorem natDegree_hahnSeries_le (s : ℝ) (hs : 0 < s) (n : ℕ) :
    (hahnSeries s hs n).natDegree ≤ n := by
  unfold hahnSeries
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_C_mul_le _ _).trans ((natDegree_risingBasis j).le.trans
    (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj))

theorem coeff_hahnSeries_top (s : ℝ) (hs : 0 < s) (n : ℕ) :
    (hahnSeries s hs n).coeff n = hahnCoefficient s hs n n := by
  rw [hahnSeries, finsetSum_coeff, Finset.sum_eq_single n]
  · have hc : (risingBasis n).coeff n = 1 := by
      simpa only [natDegree_risingBasis] using (monic_risingBasis n).coeff_natDegree
    rw [coeff_C_mul, hc, mul_one]
  · intro j hj hjn
    rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt]
    · simp only [mul_zero]
    · rw [natDegree_risingBasis]
      have := Finset.mem_range.mp hj
      omega
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim

theorem natDegree_hahnSeries (s : ℝ) (hs : 0 < s) (n : ℕ) :
    (hahnSeries s hs n).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero (natDegree_hahnSeries_le s hs n)
  rw [coeff_hahnSeries_top]
  exact hahnCoefficient_self_ne_zero s hs n

theorem leadingCoeff_hahnSeries (s : ℝ) (hs : 0 < s) (n : ℕ) :
    (hahnSeries s hs n).leadingCoeff = hahnCoefficient s hs n n := by
  rw [← coeff_natDegree, natDegree_hahnSeries, coeff_hahnSeries_top]

theorem realHahnPolynomial_eval_neg_two (s : ℝ) (hs : 0 < s) (n : ℕ) :
    (realHahnPolynomial s hs n).eval (-2) = hahnScale s hs n := by
  rw [realHahnPolynomial, eval_mul, eval_C, hahnSeries_eval_neg_two, mul_one]

theorem realHahnPolynomial_ne_zero (s : ℝ) (hs : 0 < s) (n : ℕ) :
    realHahnPolynomial s hs n ≠ 0 := by
  rw [realHahnPolynomial]
  exact mul_ne_zero (C_ne_zero.mpr (ne_of_gt (hahnScale_pos s hs n)))
    (hahnSeries_ne_zero s hs n)

theorem natDegree_realHahnPolynomial (s : ℝ) (hs : 0 < s) (n : ℕ) :
    (realHahnPolynomial s hs n).natDegree = n := by
  rw [realHahnPolynomial, natDegree_C_mul (ne_of_gt (hahnScale_pos s hs n)), natDegree_hahnSeries]

theorem leadingCoeff_realHahnPolynomial (s : ℝ) (hs : 0 < s) (n : ℕ) :
    (realHahnPolynomial s hs n).leadingCoeff =
      (-1 : ℝ)^n * (ascPochhammer ℝ n).eval ((n : ℝ) + 2*s+2) / (n.factorial : ℝ) := by
  rw [realHahnPolynomial, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_hahnSeries]
  rw [hahnScale, hahnCoefficient, ascPochhammer_eval_neg_nat_self]
  have ha := ne_of_gt (ascPochhammer_pos n (2 : ℝ) (by norm_num))
  have hb := ne_of_gt (ascPochhammer_pos n (s+3/2) (by linarith))
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  generalize (ascPochhammer ℝ n).eval 2 = a at *
  generalize (ascPochhammer ℝ n).eval (s+3/2) = b at *
  generalize (ascPochhammer ℝ n).eval ((n:ℝ)+2*s+2) = c at *
  field_simp

end CauchyMoments
end
