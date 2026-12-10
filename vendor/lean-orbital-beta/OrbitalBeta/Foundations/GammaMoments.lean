module

public import OrbitalBeta.Draft.Definitions
public import Mathlib.Probability.Moments.Variance

/-! Integer moments of the actual Mathlib Gamma measures. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal
namespace OrbitalBeta.Foundations

theorem integrable_gammaPDFReal {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Integrable (gammaPDFReal a r) := by
  refine ⟨(measurable_gammaPDFReal a r).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (gammaPDFReal_nonneg ha hr))]
  change (∫⁻ x, gammaPDF a r x) < ∞
  rw [lintegral_gammaPDF_eq_one ha hr]
  exact ENNReal.one_lt_top

theorem integral_gammaPDFReal {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ x, gammaPDFReal a r x = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (gammaPDFReal_nonneg ha hr))
    (measurable_gammaPDFReal a r).aestronglyMeasurable]
  change ENNReal.toReal (∫⁻ x, gammaPDF a r x) = 1
  rw [lintegral_gammaPDF_eq_one ha hr, ENNReal.toReal_one]

theorem gammaPDFReal_mul_pow_ae {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (n : ℕ) :
    (fun x => gammaPDFReal a r x * x^n) =ᵐ[volume]
      (fun x => (Gamma (a + n) / (Gamma a * r^n)) * gammaPDFReal (a + n) r x) := by
  filter_upwards [volume.ae_ne (0 : ℝ)] with x hx0
  rcases lt_or_gt_of_ne hx0 with hx | hx
  · simp only [gammaPDFReal, ite_eq_right (not_le.mpr hx), zero_mul, mul_zero]
  · have hrpow : r ^ (a + (n : ℝ)) = r^a * r^n := by
      rw [Real.rpow_add hr, Real.rpow_natCast]
    have hxpow : x ^ (a + (n : ℝ) - 1) = x ^ (a-1) * x^n := by
      rw [show a + (n : ℝ) - 1 = (a-1) + n by ring,
        Real.rpow_add hx, Real.rpow_natCast]
    simp only [gammaPDFReal, ite_eq_left hx.le, hrpow, hxpow]
    field_simp [(Gamma_pos_of_pos ha).ne',
      (Gamma_pos_of_pos (add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg n))).ne', hr.ne']

theorem integral_pow_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (n : ℕ) :
    ∫ x, x^n ∂gammaMeasure a r = Gamma (a+n) / (Gamma a * r^n) := by
  unfold gammaMeasure gammaPDF
  rw [integral_withDensity_eq_integral_toReal_smul
    (measurable_gammaPDFReal a r).ennreal_ofReal
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr _), smul_eq_mul]
  rw [integral_congr_ae (gammaPDFReal_mul_pow_ae ha hr n), integral_const_mul,
    integral_gammaPDFReal (add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg n)) hr, mul_one]

theorem integrable_pow_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (n : ℕ) :
    Integrable (fun x : ℝ => x^n) (gammaMeasure a r) := by
  unfold gammaMeasure gammaPDF
  rw [integrable_withDensity_iff_integrable_smul'
    (measurable_gammaPDFReal a r).ennreal_ofReal
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr _), smul_eq_mul]
  exact ((integrable_gammaPDFReal
    (add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg n)) hr).const_mul _).congr
      (gammaPDFReal_mul_pow_ae ha hr n).symm

theorem integrable_id_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Integrable (fun x : ℝ => x) (gammaMeasure a r) := by
  simpa only [pow_one] using integrable_pow_gammaMeasure ha hr 1

theorem integral_id_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ x : ℝ, x ∂gammaMeasure a r = a / r := by
  calc
    _ = Gamma (a+1) / (Gamma a * r) := by
      simpa only [pow_one, Nat.cast_one] using integral_pow_gammaMeasure ha hr 1
    _ = a / r := by
      rw [Gamma_add_one ha.ne']
      field_simp [(Gamma_pos_of_pos ha).ne']

theorem integral_sq_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ x : ℝ, x^2 ∂gammaMeasure a r = a * (a+1) / r^2 := by
  rw [integral_pow_gammaMeasure ha hr 2,
    show a + (2 : ℕ) = (a+1)+1 by push_cast; ring,
    Gamma_add_one (by linarith : a+1 ≠ 0), Gamma_add_one ha.ne']
  field_simp [(Gamma_pos_of_pos ha).ne']

theorem memLp_two_id_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    MemLp (fun x : ℝ => x) 2 (gammaMeasure a r) :=
  (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2
    (integrable_pow_gammaMeasure ha hr 2)

theorem variance_id_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    variance (fun x : ℝ => x) (gammaMeasure a r) = a / r^2 := by
  let : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  rw [variance_eq_sub (memLp_two_id_gammaMeasure ha hr)]
  change (∫ x : ℝ, x^2 ∂gammaMeasure a r) - (∫ x : ℝ, x ∂gammaMeasure a r)^2 = _
  rw [integral_sq_gammaMeasure ha hr, integral_id_gammaMeasure ha hr]
  field_simp; ring

theorem integral_id_normalized_gammaMeasure {θ : ℝ} (hθ : 0 < θ) :
    ∫ x : ℝ, x ∂gammaMeasure θ θ = 1 := by
  rw [integral_id_gammaMeasure hθ hθ, div_self hθ.ne']

theorem variance_id_normalized_gammaMeasure {θ : ℝ} (hθ : 0 < θ) :
    variance (fun x : ℝ => x) (gammaMeasure θ θ) = 1 / θ := by
  rw [variance_id_gammaMeasure hθ hθ]
  field_simp

theorem integral_sub_one_sq_normalized_gammaMeasure {θ : ℝ} (hθ : 0 < θ) :
    ∫ x : ℝ, (x-1)^2 ∂gammaMeasure θ θ = 1 / θ := by
  have h := variance_eq_integral (μ := gammaMeasure θ θ) (X := fun x : ℝ => x)
    measurable_id.aemeasurable
  rw [integral_id_normalized_gammaMeasure hθ,
    variance_id_normalized_gammaMeasure hθ] at h
  exact h.symm

theorem memLp_two_sub_one_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    MemLp (fun x : ℝ => x-1) 2 (gammaMeasure a r) := by
  let : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  exact (memLp_two_id_gammaMeasure ha hr).sub (memLp_const 1)

theorem integral_sub_one_normalized_gammaMeasure {θ : ℝ} (hθ : 0 < θ) :
    ∫ x : ℝ, x-1 ∂gammaMeasure θ θ = 0 := by
  let : IsProbabilityMeasure (gammaMeasure θ θ) := isProbabilityMeasure_gammaMeasure hθ hθ
  rw [integral_sub (integrable_id_gammaMeasure hθ hθ) (integrable_const 1),
    integral_id_normalized_gammaMeasure hθ]
  simp

end OrbitalBeta.Foundations
