module

public import LaguerreEvolution.Internal.DyadicAbsoluteSign
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! Measurability of sign and continuity of signed differences. -/

public section

open Set Filter MeasureTheory
open scoped Topology

namespace LaguerreGeneral.Internal

lemma real_sign_abs_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> rw [h] <;> norm_num

lemma real_sign_measurable : Measurable Real.sign := by
  unfold Real.sign
  exact measurable_const.ite (measurableSet_lt measurable_id measurable_const)
    (measurable_const.ite (measurableSet_lt measurable_const measurable_id) measurable_const)

lemma dyadicAbsoluteSlope_continuous (n : ℕ) : Continuous (dyadicAbsoluteSlope n) := by
  exact continuous_iff_continuousAt.mpr fun x => (hasDerivAt_dyadicAbsoluteSlope n x).continuousAt

lemma signed_difference_continuous (g : ℝ → ℝ) (hg : Continuous g) :
    Continuous (fun z : ℝ × ℝ => Real.sign (z.1 - z.2) * (g z.1 - g z.2)) := by
  have hc : Continuous (fun z : ℝ × ℝ => g z.1 - g z.2) :=
    (hg.comp continuous_fst).sub (hg.comp continuous_snd)
  have h : Continuous (fun z : ℝ × ℝ => if z.1 ≤ z.2 then -(g z.1 - g z.2) else g z.1 - g z.2) :=
    hc.neg.if_le hc continuous_fst continuous_snd
      (fun z hz => by change -(g z.1 - g z.2) = g z.1 - g z.2; rw [hz, sub_self, neg_zero])
  convert h using 1
  funext z
  rcases lt_trichotomy z.1 z.2 with hz | hz | hz
  · simp only [Real.sign_of_neg (sub_neg.mpr hz), neg_one_mul, ite_eq_left hz.le]
  · simp only [hz, sub_self, Real.sign_zero, mul_zero, le_refl, ite_true, neg_zero]
  · simp only [Real.sign_of_pos (sub_pos.mpr hz), one_mul, ite_eq_right (not_le.mpr hz)]

end LaguerreGeneral.Internal
