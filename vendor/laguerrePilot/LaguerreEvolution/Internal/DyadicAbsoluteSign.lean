module

public import LaguerreEvolution.Internal.DyadicAbsoluteBounds
import Mathlib.Tactic

/-! The actual first derivatives converge pointwise to sign, including zero. -/

public section

open Filter
open scoped BigOperators Topology

namespace LaguerreGeneral.Internal

lemma softAbsoluteSlope_sign_error (ε x : ℝ) (hε : 0 < ε) (hx : x ≠ 0) :
    |softAbsoluteSlope ε x - Real.sign x| ≤ ε / |x| := by
  have hr := softAbsolute_radius_pos ε x hε
  obtain ⟨he, hax, hup⟩ := softAbsolute_radius_bounds ε x hε
  have ha : 0 < |x| := abs_pos.mpr hx
  have herr : 1 - |x| / Real.sqrt (x ^ 2 + ε ^ 2) ≤ ε / |x| := by
    calc
      _ = (Real.sqrt (x ^ 2 + ε ^ 2) - |x|) / Real.sqrt (x ^ 2 + ε ^ 2) := by field_simp
      _ ≤ ε / Real.sqrt (x ^ 2 + ε ^ 2) := div_le_div_of_nonneg_right (by linarith) hr.le
      _ ≤ _ := div_le_div_of_nonneg_left hε.le ha hax
  have hs := abs_le.mp (softAbsoluteSlope_abs_le_one ε x hε)
  rcases lt_or_gt_of_ne hx with hn | hp
  · rw [Real.sign_of_neg hn, sub_neg_eq_add, abs_of_nonneg (by linarith [hs.1])]
    dsimp only [softAbsoluteSlope]
    convert herr using 1
    rw [abs_of_neg hn]
    ring
  · rw [Real.sign_of_pos hp, softAbsoluteSlope]
    rw [abs_of_nonpos (by exact sub_nonpos.mpr ((div_le_one hr).mpr (by simpa [abs_of_pos hp] using hax)))]
    simpa only [abs_of_pos hp, neg_sub] using herr

lemma dyadicAbsoluteSlope_sign_error (n : ℕ) (x : ℝ) (hx : x ≠ 0) :
    |dyadicAbsoluteSlope n x - Real.sign x| ≤ (1 / (n + 1 : ℝ)) / |x| := by
  have hN : 0 < (n + 1 : ℝ) := by positivity
  have ha : 0 < |x| := abs_pos.mpr hx
  have h := (Finset.abs_sum_le_sum_abs
    (fun k => softAbsoluteSlope (absoluteScale (k + 1)) x - Real.sign x)
      (Finset.range (n + 1))).trans
    (Finset.sum_le_sum fun k _ => softAbsoluteSlope_sign_error _ x (absoluteScale_pos _) hx)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, ← Finset.sum_div, absoluteScale_sum] at h
  have hid : dyadicAbsoluteSlope n x - Real.sign x =
      ((∑ k ∈ Finset.range (n + 1), softAbsoluteSlope (absoluteScale (k + 1)) x) -
        (n + 1 : ℝ) * Real.sign x) / (n + 1 : ℝ) := by
    unfold dyadicAbsoluteSlope
    field_simp
  rw [hid, abs_div, abs_of_pos hN]
  have hh : (1 - absoluteScale (n + 1)) / |x| ≤ 1 / |x| := by
    exact div_le_div_of_nonneg_right (by linarith [absoluteScale_pos (n + 1)]) ha.le
  calc
    _ ≤ (1 / |x|) / (n + 1 : ℝ) := div_le_div_of_nonneg_right (h.trans hh) hN.le
    _ = _ := by ring

lemma tendsto_dyadicAbsoluteSlope (x : ℝ) :
    Tendsto (fun n => dyadicAbsoluteSlope n x) atTop (𝓝 (Real.sign x)) := by
  by_cases hx : x = 0
  · subst x
    simp only [(dyadicAbsolute_zero _).2, Real.sign_zero]
    exact tendsto_const_nhds
  have hlim : Tendsto (fun n : ℕ => (1 / (n + 1 : ℝ)) / |x|) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const |x|
  have hdiff : Tendsto (fun n => dyadicAbsoluteSlope n x - Real.sign x) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => ?_) hlim
    simpa only [Real.norm_eq_abs] using dyadicAbsoluteSlope_sign_error n x hx
  convert hdiff.add_const (Real.sign x) using 1 <;> simp only [sub_add_cancel, zero_add]

end LaguerreGeneral.Internal
