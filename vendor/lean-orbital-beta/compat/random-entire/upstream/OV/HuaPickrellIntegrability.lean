module

public import OV.HuaPickrellPowers
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! # The integrable scalar envelope for Hua–Pickrell normalization

After canceling the Vandermonde growth, the exact admissibility condition
Re(s)>-1/2 makes the remaining one-variable envelope integrable.
-/

@[expose] public section

open MeasureTheory

namespace OV.Ensembles

/-- The imaginary part of s contributes a bounded positive factor. -/
theorem hpOneBody_one_le (β : ℝ) (s : ℂ) (x : ℝ) :
    hpOneBody β s 1 x ≤
      Real.exp (|s.im| * Real.pi) * (1 + x ^ 2) ^ (-(s.re + 1)) := by
  have ht : |Real.arctan x| ≤ Real.pi / 2 := (abs_lt.mpr (Real.arctan_mem_Ioo x)).le
  have he : 2 * s.im * Real.arctan x ≤ |s.im| * Real.pi := by
    calc
      _ ≤ |2 * s.im * Real.arctan x| := le_abs_self _
      _ = 2 * |s.im| * |Real.arctan x| := by simp [abs_mul]
      _ ≤ _ := by nlinarith [abs_nonneg s.im]
  unfold hpOneBody hpShift
  simp only [Nat.cast_one, sub_self, mul_zero, zero_div, zero_add]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he)
    (Real.rpow_nonneg (by positivity) _)).trans_eq (mul_comm _ _)

/-- This scalar integrability result is proved internally, rather than taken
from the finite-dimensional ensemble input. No condition on beta is needed
because the dimension shift vanishes at N=1. -/
theorem integrable_hpOneBody_one (β : ℝ) (s : HPParameter) :
    Integrable (hpOneBody β s.value 1) (volume : Measure ℝ) := by
  have hb : Integrable (fun x : ℝ => (1 + x ^ 2) ^ (-(s.value.re + 1))) := by
    have hdim : (Module.finrank ℝ ℝ : ℝ) < 2 * (s.value.re + 1) := by
      norm_num only [Module.finrank_self, Nat.cast_one]
      linarith [s.admissible]
    convert (integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure ℝ)) hdim) using 1
    funext x
    rw [Real.norm_eq_abs, sq_abs]
    congr 1
    ring
  apply (hb.const_mul (Real.exp (|s.value.im| * Real.pi))).mono'
    (measurable_hpOneBody β s.value 1).aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_pos (hpOneBody_pos β s.value 1 x)]
  exact hpOneBody_one_le β s.value x

/-- Extracting the exact Vandermonde exponent leaves the same integrable
scalar factor in every dimension. -/
theorem hpOneBody_cancel_growth (β : ℝ) (s : ℂ) (N : ℕ) (x : ℝ) :
    hpOneBody β s N x * (1 + x ^ 2) ^ (β * ((N : ℝ) - 1) / 2) =
      hpOneBody β s 1 x := by
  unfold hpOneBody hpShift
  simp only [Nat.cast_one, sub_self, mul_zero, zero_div, zero_add]
  rw [mul_right_comm, ← Real.rpow_add (by positivity : 0 < 1 + x ^ 2)]
  congr 2
  ring

end OV.Ensembles
