module

public import LaguerreGeneral.Internal.ResidueDensity
public import Mathlib.Probability.Distributions.Beta
import Mathlib.Tactic

public section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Set

namespace LaguerreGeneral.Internal

/-- The one-dimensional Beta integral in the nonnegative-integral convention
used for the literal density measure. -/
lemma lintegral_beta_power (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (a - 1) * (1 - t) ^ (b - 1)) =
      ENNReal.ofReal (beta a b) := by
  have hB := beta_pos ha hb
  have hpoint (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      ENNReal.ofReal (t ^ (a - 1) * (1 - t) ^ (b - 1)) =
        ENNReal.ofReal (beta a b) * betaPDF a b t := by
    rw [betaPDF_of_pos_lt_one ht.1 ht.2, ← ENNReal.ofReal_mul hB.le]
    congr 1
    field_simp [hB.ne']
  rw [setLIntegral_congr_fun measurableSet_Ioo hpoint,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hs : ∫⁻ t in Ioo (0 : ℝ) 1, betaPDF a b t = 1 := by
    rw [← lintegral_betaPDF_eq_one ha hb, lintegral_betaPDF]
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro t ht
    exact betaPDF_of_pos_lt_one ht.1 ht.2
  rw [hs, mul_one]

/-- Scalar substitution t=s*v on an open positive interval. -/
lemma lintegral_Ioo_mul_substitution (s : ℝ) (hs : 0 < s) (g : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioo (0 : ℝ) s, g t =
      ENNReal.ofReal s * ∫⁻ v in Ioo (0 : ℝ) 1, g (s * v) := by
  have himage : (fun v : ℝ => s * v) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) s := by
    ext t
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨mul_pos hs hv.1, by nlinarith only [hs, hv.2]⟩
    · intro ht
      refine ⟨t / s, ⟨div_pos ht.1 hs, (div_lt_one hs).mpr ht.2⟩, ?_⟩
      field_simp
  have hf (v : ℝ) (_ : v ∈ Ioo (0 : ℝ) 1) :
      HasFDerivWithinAt (fun v : ℝ => s * v)
        (s • ContinuousLinearMap.id ℝ ℝ) (Ioo (0 : ℝ) 1) v := by
    exact ((hasFDerivAt_id v).const_smul s).hasFDerivWithinAt
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume measurableSet_Ioo hf
    (fun _ _ _ _ h => mul_left_cancel₀ hs.ne' h) g
  rw [himage] at h
  have hdet : |(s • ContinuousLinearMap.id ℝ ℝ).toLinearMap.det| = s := by
    simp only [ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id,
      LinearMap.det_smul, Module.finrank_self, pow_one, LinearMap.det_id, mul_one,
      abs_of_pos hs]
  simp_rw [hdet] at h
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h
  exact h

lemma lintegral_scaled_beta_power (a b s : ℝ) (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    ∫⁻ t in Ioo (0 : ℝ) s, ENNReal.ofReal (t ^ (a - 1) * (s - t) ^ (b - 1)) =
      ENNReal.ofReal (beta a b * s ^ (a + b - 1)) := by
  rw [lintegral_Ioo_mul_substitution s hs]
  have hpoint (v : ℝ) (hv : v ∈ Ioo (0 : ℝ) 1) :
      ENNReal.ofReal ((s * v) ^ (a - 1) * (s - s * v) ^ (b - 1)) =
        ENNReal.ofReal (s ^ (a + b - 2)) *
          ENNReal.ofReal (v ^ (a - 1) * (1 - v) ^ (b - 1)) := by
    rw [show s - s * v = s * (1 - v) by ring,
      Real.mul_rpow hs.le hv.1.le, Real.mul_rpow hs.le (sub_pos.mpr hv.2).le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _)]
    congr 1
    rw [show a + b - 2 = (a - 1) + (b - 1) by ring, Real.rpow_add hs]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioo hpoint,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_beta_power a b ha hb,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _), ← ENNReal.ofReal_mul hs.le]
  congr 1
  calc
    s * (s ^ (a + b - 2) * beta a b) = beta a b * (s ^ (a + b - 2) * s ^ (1 : ℝ)) := by
      rw [Real.rpow_one]; ring
    _ = _ := by rw [← Real.rpow_add hs]; congr 2; ring

end LaguerreGeneral.Internal
