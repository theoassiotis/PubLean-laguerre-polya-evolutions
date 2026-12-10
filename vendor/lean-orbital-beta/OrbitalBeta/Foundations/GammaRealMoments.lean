module

public import OrbitalBeta.Foundations.GammaMoments

/-! Real Gamma moments, including negative moments in their exact integrable range. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal
namespace OrbitalBeta.Foundations

theorem gammaPDFReal_mul_rpow_ae {a r s : ℝ} (ha : 0 < a) (hr : 0 < r)
    (has : 0 < a+s) :
    (fun x => gammaPDFReal a r x * x^s) =ᵐ[volume]
      (fun x => (Gamma (a+s) / (Gamma a * r^s)) * gammaPDFReal (a+s) r x) := by
  filter_upwards [volume.ae_ne (0 : ℝ)] with x hx0
  rcases lt_or_gt_of_ne hx0 with hx | hx
  · simp only [gammaPDFReal, ite_eq_right (not_le.mpr hx), zero_mul, mul_zero]
  · have hrpow : r ^ (a+s) = r^a * r^s := Real.rpow_add hr a s
    have hxpow : x ^ (a+s-1) = x ^ (a-1) * x^s := by
      rw [show a+s-1 = (a-1)+s by ring, Real.rpow_add hx]
    simp only [gammaPDFReal, ite_eq_left hx.le, hrpow, hxpow]
    field_simp [(Gamma_pos_of_pos ha).ne', (Gamma_pos_of_pos has).ne',
      (Real.rpow_pos_of_pos hr s).ne']

theorem integral_rpow_gammaMeasure {a r s : ℝ} (ha : 0 < a) (hr : 0 < r)
    (has : 0 < a+s) :
    ∫ x : ℝ, x^s ∂gammaMeasure a r = Gamma (a+s) / (Gamma a * r^s) := by
  unfold gammaMeasure gammaPDF
  rw [integral_withDensity_eq_integral_toReal_smul
    (measurable_gammaPDFReal a r).ennreal_ofReal
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr _), smul_eq_mul]
  rw [integral_congr_ae (gammaPDFReal_mul_rpow_ae ha hr has), integral_const_mul,
    integral_gammaPDFReal has hr, mul_one]

theorem integrable_rpow_gammaMeasure {a r s : ℝ} (ha : 0 < a) (hr : 0 < r)
    (has : 0 < a+s) : Integrable (fun x : ℝ => x^s) (gammaMeasure a r) := by
  unfold gammaMeasure gammaPDF
  rw [integrable_withDensity_iff_integrable_smul'
    (measurable_gammaPDFReal a r).ennreal_ofReal
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr _), smul_eq_mul]
  exact ((integrable_gammaPDFReal has hr).const_mul _).congr
    (gammaPDFReal_mul_rpow_ae ha hr has).symm

theorem integral_inv_pow_gammaMeasure_rate_one {a : ℝ} (ha : 0 < a) (n : ℕ)
    (hn : (n : ℝ) < a) :
    ∫ x : ℝ, (x^n)⁻¹ ∂gammaMeasure a 1 = Gamma (a-n) / Gamma a := by
  have h := integral_rpow_gammaMeasure (s := -(n : ℝ)) ha zero_lt_one (by linarith)
  simpa only [Real.rpow_neg_natCast, zpow_neg, zpow_natCast, one_pow, inv_one, Real.one_rpow, mul_one,
    sub_eq_add_neg] using h

theorem integrable_inv_pow_gammaMeasure_rate_one {a : ℝ} (ha : 0 < a) (n : ℕ)
    (hn : (n : ℝ) < a) :
    Integrable (fun x : ℝ => (x^n)⁻¹) (gammaMeasure a 1) := by
  have h := integrable_rpow_gammaMeasure (s := -(n : ℝ)) ha zero_lt_one (by linarith)
  simpa only [Real.rpow_neg_natCast, zpow_neg, zpow_natCast] using h

end OrbitalBeta.Foundations
