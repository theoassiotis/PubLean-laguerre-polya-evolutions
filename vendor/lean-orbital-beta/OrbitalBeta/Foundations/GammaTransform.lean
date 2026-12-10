module

public import OrbitalBeta.Foundations.GammaMoments
public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Transforms of the actual Mathlib Gamma measures. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal
namespace OrbitalBeta.Foundations

theorem gammaPDFReal_mul_exp_ae {a r t : ℝ} (ha : 0 < a) (hr : 0 < r)
    (ht : t < r) :
    (fun x => gammaPDFReal a r x * Real.exp (t*x)) =ᵐ[volume]
      (fun x => (r / (r-t))^a * gammaPDFReal a (r-t) x) := by
  filter_upwards [volume.ae_ne (0 : ℝ)] with x hx0
  rcases lt_or_gt_of_ne hx0 with hx | hx
  · simp only [gammaPDFReal, ite_eq_right (not_le.mpr hx), zero_mul, mul_zero]
  · simp only [gammaPDFReal, ite_eq_left hx.le]
    rw [Real.div_rpow hr.le (sub_pos.mpr ht).le]
    rw [show -(r*x) = -((r-t)*x) + -(t*x) by ring, Real.exp_add]
    field_simp [(Real.rpow_pos_of_pos (sub_pos.mpr ht) a).ne']
    rw [← Real.exp_add]
    simp

theorem integrable_exp_mul_gammaMeasure {a r t : ℝ} (ha : 0 < a) (hr : 0 < r)
    (ht : t < r) : Integrable (fun x : ℝ => Real.exp (t*x)) (gammaMeasure a r) := by
  unfold gammaMeasure gammaPDF
  rw [integrable_withDensity_iff_integrable_smul'
    (measurable_gammaPDFReal a r).ennreal_ofReal
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr _), smul_eq_mul]
  exact ((integrable_gammaPDFReal ha (sub_pos.mpr ht)).const_mul _).congr
    (gammaPDFReal_mul_exp_ae ha hr ht).symm

theorem mgf_id_gammaMeasure {a r t : ℝ} (ha : 0 < a) (hr : 0 < r) (ht : t < r) :
    mgf id (gammaMeasure a r) t = (r / (r-t))^a := by
  unfold mgf gammaMeasure gammaPDF
  rw [integral_withDensity_eq_integral_toReal_smul
    (measurable_gammaPDFReal a r).ennreal_ofReal
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr _), smul_eq_mul, id_eq]
  rw [integral_congr_ae (gammaPDFReal_mul_exp_ae ha hr ht), integral_const_mul,
    integral_gammaPDFReal ha (sub_pos.mpr ht), mul_one]

theorem Iio_subset_integrableExpSet_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Iio r ⊆ integrableExpSet id (gammaMeasure a r) := by
  intro t ht
  exact integrable_exp_mul_gammaMeasure ha hr ht

theorem Iio_subset_interior_integrableExpSet_gammaMeasure {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r) :
    Iio r ⊆ interior (integrableExpSet id (gammaMeasure a r)) := by
  exact interior_maximal (Iio_subset_integrableExpSet_gammaMeasure ha hr) isOpen_Iio

theorem analyticOnNhd_complexMGF_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    AnalyticOnNhd ℂ (complexMGF id (gammaMeasure a r)) {z : ℂ | z.re < r} := by
  exact analyticOnNhd_complexMGF.mono fun z hz =>
    Iio_subset_interior_integrableExpSet_gammaMeasure ha hr hz

theorem mgf_id_gammaMeasure' {a r t : ℝ} (ha : 0 < a) (hr : 0 < r) (ht : t < r) :
    mgf id (gammaMeasure a r) t = (1 - t/r)^(-a) := by
  rw [mgf_id_gammaMeasure ha hr ht, Real.rpow_neg_eq_inv_rpow]
  congr 1
  field_simp

theorem analyticOnNhd_gamma_transform {a r : ℝ} (hr : 0 < r) :
    AnalyticOnNhd ℂ (fun z : ℂ => (1-z/(r:ℂ))^(-(a:ℂ))) {z : ℂ | z.re < r} := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt Complex.continuous_re continuous_const)
  intro z hz
  have hb : DifferentiableAt ℂ (fun z : ℂ => 1-z/(r:ℂ)) z := by fun_prop
  apply (hb.cpow_const ?_).differentiableWithinAt
  apply Or.inl
  simp only [Complex.sub_re, Complex.one_re, Complex.div_ofReal_re]
  exact sub_pos.mpr ((div_lt_one hr).mpr hz)

theorem complexMGF_id_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    {z : ℂ} (hz : z.re < r) :
    complexMGF id (gammaMeasure a r) z = (1-z/(r:ℂ))^(-(a:ℂ)) := by
  have hreal : ∃ᶠ (t : ℝ) in 𝓝[≠] 0,
      complexMGF id (gammaMeasure a r) t = (1-(t:ℂ)/(r:ℂ))^(-(a:ℂ)) := by
    have ht0 : ∀ᶠ (t : ℝ) in 𝓝 0, t < r := eventually_lt_nhds hr
    have ht : ∀ᶠ (t : ℝ) in 𝓝[≠] 0, t < r := ht0.filter_mono nhdsWithin_le_nhds
    apply (ht.mono fun t ht => ?_).frequently
    rw [complexMGF_ofReal, mgf_id_gammaMeasure' ha hr ht]
    have hpos : 0 < 1-t/r := sub_pos.mpr ((div_lt_one hr).mpr ht)
    simpa only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div,
      Complex.ofReal_neg] using Complex.ofReal_cpow hpos.le (-a)
  have hfreq : ∃ᶠ (z : ℂ) in 𝓝[≠] 0,
      complexMGF id (gammaMeasure a r) z = (1-z/(r:ℂ))^(-(a:ℂ)) := by
    rw [frequently_iff_seq_forall] at hreal ⊢
    obtain ⟨xs, hx_tendsto, hx_eq⟩ := hreal
    refine ⟨fun n => xs n, ?_, fun n => hx_eq n⟩
    rw [tendsto_nhdsWithin_iff] at hx_tendsto ⊢
    constructor
    · simpa only [Function.comp_def, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto (0:ℝ)).comp hx_tendsto.1
    · simpa using hx_tendsto.2
  exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    (analyticOnNhd_complexMGF_gammaMeasure ha hr) (analyticOnNhd_gamma_transform hr)
    ((convex_Iio r).linear_preimage Complex.reLm).isPreconnected
    (z₀ := 0) (by simpa) hfreq hz

theorem charFun_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (x : ℝ) :
    charFun (gammaMeasure a r) x = (1-Complex.I*(x:ℂ)/(r:ℂ))^(-(a:ℂ)) := by
  rw [← complexMGF_id_mul_I, complexMGF_id_gammaMeasure ha hr (by simpa)]
  congr 2
  ring

theorem charFun_centered_scaled_gammaMeasure {θ : ℝ} (hθ : 0 < θ) (α x : ℝ) :
    charFun ((gammaMeasure θ θ).map (fun y : ℝ => α*(y-1))) x =
      OrbitalBeta.Draft.gammaFactor α θ x := by
  rw [show (fun y : ℝ => α*(y-1)) = (fun y : ℝ => y + (-α)) ∘ (fun y : ℝ => α*y) by
    funext y
    simp only [Function.comp_apply]
    ring]
  rw [← Measure.map_map (by fun_prop) (by fun_prop), charFun_map_add_const,
    charFun_map_mul, charFun_gammaMeasure hθ hθ]
  unfold OrbitalBeta.Draft.gammaFactor
  rw [Complex.cpow_neg]
  simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_mul, Complex.ofReal_neg,
    div_eq_mul_inv]
  rw [mul_comm]
  congr 1
  · congr 1
    ring
  · congr 2
    ring

theorem integral_exp_centered_scaled_gammaMeasure {θ : ℝ} (hθ : 0 < θ) (α x : ℝ) :
    (∫ y : ℝ, Complex.exp (Complex.I*(x:ℂ)*(α*(y-1):ℝ)) ∂gammaMeasure θ θ) =
      OrbitalBeta.Draft.gammaFactor α θ x := by
  rw [← charFun_centered_scaled_gammaMeasure hθ α x, charFun_apply_real,
    integral_map (by fun_prop) (by fun_prop)]
  congr 1
  funext y
  congr 1
  push_cast
  ring

end OrbitalBeta.Foundations
