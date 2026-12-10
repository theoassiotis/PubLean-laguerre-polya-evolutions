module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! A smooth bounded test family for the occupation of a point by a
continuous semimartingale. Its first derivative shrinks uniformly and
its second derivative converges to `-2` at zero and to zero elsewhere. -/

@[expose] public section

open Filter
open scoped Topology

namespace GLNSpde

noncomputable def occupationTest (a x : ℝ) : ℝ := a⁻¹ ^ 2 / (1 + (a * x) ^ 2)

noncomputable def occupationTest' (a x : ℝ) : ℝ := -2 / a * (a * x) / (1 + (a * x) ^ 2) ^ 2

noncomputable def occupationTest'' (a x : ℝ) : ℝ := (6 * (a * x) ^ 2 - 2) / (1 + (a * x) ^ 2) ^ 3

private theorem positive_denominator (a x : ℝ) : 0 < 1 + (a * x) ^ 2 :=
  add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)

theorem contDiff_occupationTest (a : ℝ) : ContDiff ℝ 2 (occupationTest a) :=
  contDiff_const.div (contDiff_const.add ((contDiff_const.mul contDiff_id).pow 2))
    (fun x => ne_of_gt (positive_denominator a x))

private theorem hasDerivAt_linear (a x : ℝ) :
    HasDerivAt (fun y : ℝ => a * y) a x := by
  simpa only [mul_one] using (hasDerivAt_id' x).const_mul a

private theorem hasDerivAt_denominator (a x : ℝ) :
    HasDerivAt (fun y : ℝ => 1 + (a * y) ^ 2) (2 * (a * x) * a) x := by
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using
    ((hasDerivAt_linear a x).fun_pow 2).const_add 1

theorem hasDerivAt_occupationTest {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    HasDerivAt (occupationTest a) (occupationTest' a x) x := by
  unfold occupationTest
  convert (hasDerivAt_const x (a⁻¹ ^ 2)).fun_div (hasDerivAt_denominator a x)
    (ne_of_gt (positive_denominator a x)) using 1
  unfold occupationTest'
  field_simp [ha, ne_of_gt (positive_denominator a x)]
  ring

theorem hasDerivAt_occupationTest' {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    HasDerivAt (occupationTest' a) (occupationTest'' a x) x := by
  have hd := (hasDerivAt_denominator a x).fun_pow 2
  unfold occupationTest'
  convert ((hasDerivAt_linear a x).const_mul (-2 / a)).fun_div hd
    (pow_ne_zero _ (ne_of_gt (positive_denominator a x))) using 1
  unfold occupationTest''
  field_simp [ha, ne_of_gt (positive_denominator a x)]
  ring

theorem norm_occupationTest_le (a x : ℝ) : ‖occupationTest a x‖ ≤ a⁻¹ ^ 2 := by
  rw [occupationTest, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (positive_denominator a x).le)]
  exact div_le_self (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))

theorem norm_occupationTest'_le {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ‖occupationTest' a x‖ ≤ 2 / a := by
  have h1 : |a * x| ≤ 1 + (a * x) ^ 2 := by
    nlinarith [sq_nonneg (|a * x| - 1), sq_abs (a * x)]
  have h2 : (1 : ℝ) ≤ 1 + (a * x) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  have h3 : |a * x| ≤ (1 + (a * x) ^ 2) ^ 2 :=
    h1.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr h2) (positive_denominator a x).le])
  have hA : |(-2 : ℝ) / a| = 2 / a := by
    rw [abs_div, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg ha.le]
  have hD : |(1 + (a * x) ^ 2) ^ 2| = (1 + (a * x) ^ 2) ^ 2 :=
    abs_of_nonneg (sq_nonneg _)
  rw [Real.norm_eq_abs, occupationTest', abs_div, abs_mul, hA, hD]
  exact (div_le_iff₀ (sq_pos_of_pos (positive_denominator a x))).mpr
    (mul_le_mul_of_nonneg_left h3 (by positivity))

private theorem norm_occupationTest''_decay (a x : ℝ) :
    ‖occupationTest'' a x‖ ≤ 8 / (1 + (a * x) ^ 2) ^ 2 := by
  have hd := positive_denominator a x
  rw [Real.norm_eq_abs, occupationTest'', abs_div, abs_of_nonneg (pow_nonneg hd.le _)]
  apply (div_le_div_iff₀ (pow_pos hd _) (pow_pos hd _)).mpr
  have h : |6 * (a * x) ^ 2 - 2| ≤ 8 * (1 + (a * x) ^ 2) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ 6 * (a * x) ^ 2), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [sq_nonneg (a * x)]
  calc
    _ ≤ (8 * (1 + (a * x) ^ 2)) * (1 + (a * x) ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = _ := by ring

theorem norm_occupationTest''_le (a x : ℝ) : ‖occupationTest'' a x‖ ≤ 8 :=
  (norm_occupationTest''_decay a x).trans (div_le_self (by norm_num)
    (one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _)) (n := 2)))

theorem occupationTest''_tendsto {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) (x : ℝ) :
    Tendsto (fun n => occupationTest'' (a n) x) atTop (𝓝 (if x = 0 then -2 else 0)) := by
  by_cases hx : x = 0
  · subst x
    simp [occupationTest'']
  rw [ite_eq_right hx, tendsto_zero_iff_norm_tendsto_zero]
  have hsq : Tendsto (fun n => (a n * x) ^ 2) atTop atTop := by
    simp_rw [mul_pow]
    exact ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp ha).atTop_mul_const
      (sq_pos_of_ne_zero hx)
  have hD : Tendsto (fun n => (1 + (a n * x) ^ 2) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp (tendsto_atTop_add_const_left _ 1 hsq)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_nhds.div_atTop hD) (fun _ => norm_nonneg _) (fun n => norm_occupationTest''_decay (a n) x)

end GLNSpde
