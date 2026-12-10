module

public import LaguerreEvolution.Internal.SoftAbsoluteCalculus
import Mathlib.Tactic

/-! A telescoping curvature inequality across dyadic regularization scales. -/

public section

namespace LaguerreGeneral.Internal

lemma softAbsoluteSlope_abs (ε x : ℝ) (hε : 0 < ε) :
    |softAbsoluteSlope ε x| = |x| / Real.sqrt (x ^ 2 + ε ^ 2) := by
  rw [softAbsoluteSlope, abs_div, abs_of_pos (softAbsolute_radius_pos ε x hε)]

lemma softAbsoluteCurvature_dyadic_step (ε x : ℝ) (hε : 0 < ε) :
    |x| * softAbsoluteCurvature ε x ≤
      2 * (|softAbsoluteSlope ε x| - |softAbsoluteSlope (2 * ε) x|) := by
  let A := Real.sqrt (x ^ 2 + ε ^ 2)
  let C := Real.sqrt (x ^ 2 + (2 * ε) ^ 2)
  have hA : 0 < A := softAbsolute_radius_pos ε x hε
  have hC : 0 < C := softAbsolute_radius_pos (2 * ε) x (by positivity)
  have hAsq : A ^ 2 = x ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
  have hCsq : C ^ 2 = x ^ 2 + (2 * ε) ^ 2 := Real.sq_sqrt (by positivity)
  have hAC : A ≤ C := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])
  have hC2A : C ≤ 2 * A := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [sq_nonneg x]⟩
  have hbound : C * (C + A) ≤ 6 * A ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right hC2A hA.le
    nlinarith [sq_nonneg x]
  have hfactor : (C - A) * (C + A) = 3 * ε ^ 2 := by nlinarith
  have hcore : ε ^ 2 * C ≤ 2 * A ^ 2 * (C - A) := by
    have hm := mul_le_mul_of_nonneg_left hbound (sub_nonneg.mpr hAC)
    have hid := congrArg (fun q : ℝ => q * C) hfactor
    nlinarith only [hm, hid]
  have ht := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcore (abs_nonneg x))
      (mul_nonneg (pow_nonneg hA.le 3) hC.le)
  have hl : |x| * (ε ^ 2 * C) / (A ^ 3 * C) = |x| * softAbsoluteCurvature ε x := by
    change |x| * (ε ^ 2 * C) / (A ^ 3 * C) = |x| * (ε ^ 2 / A ^ 3)
    field_simp
  have hr : |x| * (2 * A ^ 2 * (C - A)) / (A ^ 3 * C) =
      2 * (|x| / A - |x| / C) := by
    field_simp
  rw [hl, hr] at ht
  simpa only [softAbsoluteSlope_abs ε x hε,
    softAbsoluteSlope_abs (2 * ε) x (by positivity)] using ht

end LaguerreGeneral.Internal
