module

public import LaguerreEvolution.Internal.DyadicAbsoluteCalculus
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Uniform approximation and the vanishing weighted-curvature estimate. -/

public section

open Filter
open scoped BigOperators Topology

namespace LaguerreGeneral.Internal

lemma dyadicAbsolute_bounds (n : ℕ) (x : ℝ) :
    0 ≤ dyadicAbsolute n x ∧ dyadicAbsolute n x ≤ |x| ∧
      |x| - dyadicAbsolute n x ≤ 1 / (n + 1 : ℝ) := by
  have hN : 0 < (n + 1 : ℝ) := by positivity
  have h0 := Finset.sum_nonneg (s := Finset.range (n + 1))
    (fun k _ => (softAbsolute_bounds (absoluteScale (k + 1)) x (absoluteScale_pos _)).1)
  have h1 := Finset.sum_le_sum (s := Finset.range (n + 1))
    (fun k _ => (softAbsolute_bounds (absoluteScale (k + 1)) x (absoluteScale_pos _)).2.1)
  have h2 := Finset.sum_le_sum (s := Finset.range (n + 1))
    (fun k _ => (softAbsolute_bounds (absoluteScale (k + 1)) x (absoluteScale_pos _)).2.2)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, Finset.sum_sub_distrib, absoluteScale_sum] at h1 h2
  refine ⟨div_nonneg h0 hN.le, (div_le_iff₀ hN).mpr (by simpa [mul_comm] using h1), ?_⟩
  unfold dyadicAbsolute
  apply (le_div_iff₀ hN).mpr
  have hid : (|x| - (∑ k ∈ Finset.range (n + 1), softAbsolute (absoluteScale (k + 1)) x) /
      (n + 1 : ℝ)) * (n + 1 : ℝ) =
      (n + 1 : ℝ) * |x| - ∑ k ∈ Finset.range (n + 1), softAbsolute (absoluteScale (k + 1)) x := by
    field_simp
  rw [hid]
  linarith [absoluteScale_pos (n + 1)]

lemma dyadicAbsoluteSlope_abs_le_one (n : ℕ) (x : ℝ) : |dyadicAbsoluteSlope n x| ≤ 1 := by
  have h := (Finset.abs_sum_le_sum_abs
    (fun k => softAbsoluteSlope (absoluteScale (k + 1)) x) (Finset.range (n + 1))).trans
    (Finset.sum_le_sum fun k _ => softAbsoluteSlope_abs_le_one (absoluteScale (k + 1)) x (absoluteScale_pos _))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add,
    Nat.cast_one] at h
  rw [dyadicAbsoluteSlope, abs_div, abs_of_pos (show 0 < (n + 1 : ℝ) by positivity)]
  exact (div_le_one (by positivity)).mpr h

lemma dyadicAbsoluteCurvature_nonneg (n : ℕ) (x : ℝ) : 0 ≤ dyadicAbsoluteCurvature n x := by
  exact div_nonneg (Finset.sum_nonneg fun k _ => softAbsoluteCurvature_nonneg _ _) (by positivity)

lemma dyadicAbsoluteCurvature_le (n : ℕ) (x : ℝ) :
    dyadicAbsoluteCurvature n x ≤
      (∑ k ∈ Finset.range (n + 1), 1 / absoluteScale (k + 1)) / (n + 1 : ℝ) := by
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun k _ => softAbsoluteCurvature_le _ x (absoluteScale_pos _)) (by positivity)

lemma dyadicAbsolute_weighted_curvature_le (n : ℕ) (x : ℝ) :
    |x| * dyadicAbsoluteCurvature n x ≤ 2 / (n + 1 : ℝ) := by
  have h := Finset.sum_le_sum (s := Finset.range (n + 1))
    (fun k _ => softAbsoluteCurvature_dyadic_step (absoluteScale (k + 1)) x (absoluteScale_pos _))
  simp only [← Finset.mul_sum, absoluteScale_succ] at h
  have htel : (∑ k ∈ Finset.range (n + 1),
      (|softAbsoluteSlope (absoluteScale (k + 1)) x| - |softAbsoluteSlope (absoluteScale k) x|)) =
      |softAbsoluteSlope (absoluteScale (n + 1)) x| - |softAbsoluteSlope (absoluteScale 0) x| := by
    exact Finset.sum_range_sub (fun k => |softAbsoluteSlope (absoluteScale k) x|) (n + 1)
  rw [htel] at h
  have hb := softAbsoluteSlope_abs_le_one (absoluteScale (n + 1)) x (absoluteScale_pos _)
  have hn := abs_nonneg (softAbsoluteSlope (absoluteScale 0) x)
  have hh : |x| * (∑ k ∈ Finset.range (n + 1), softAbsoluteCurvature (absoluteScale (k + 1)) x) ≤ 2 := by
    linarith
  simpa only [dyadicAbsoluteCurvature, mul_div_assoc] using
    div_le_div_of_nonneg_right hh (show 0 ≤ (n + 1 : ℝ) by positivity)

lemma tendsto_dyadicAbsolute (x : ℝ) : Tendsto (fun n => dyadicAbsolute n x) atTop (𝓝 |x|) := by
  have hlim : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hdiff : Tendsto (fun n => dyadicAbsolute n x - |x|) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => ?_) hlim
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (dyadicAbsolute_bounds n x).2.1)]
    linarith [(dyadicAbsolute_bounds n x).2.2]
  convert hdiff.add_const |x| using 1 <;> simp only [sub_add_cancel, zero_add]

end LaguerreGeneral.Internal
