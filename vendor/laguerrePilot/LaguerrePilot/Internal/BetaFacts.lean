module

public import LaguerrePilot.Imports
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic

public section

open scoped ENNReal

open MeasureTheory ProbabilityTheory Set

namespace LaguerrePilot.Internal

/-- Reflection symmetry of the symmetric Beta density, including its zero region. -/
lemma betaPDF_reflect (θ u : ℝ) : betaPDF θ θ (1 - u) = betaPDF θ θ u := by
  unfold betaPDF betaPDFReal
  by_cases hu : 0 < u ∧ u < 1
  · have hv : 0 < 1 - u ∧ 1 - u < 1 := by constructor <;> linarith [hu.1, hu.2]
    rw [ite_eq_left hu, ite_eq_left hv, sub_sub_cancel]
    congr 1
    ring
  · have hv : ¬ (0 < 1 - u ∧ 1 - u < 1) := by
      intro hv
      exact hu ⟨by linarith [hv.2], by linarith [hv.1]⟩
    rw [ite_eq_right hu, ite_eq_right hv]

/-- Beta measure is concentrated in the open unit interval. -/
lemma beta_ae_mem (θ : ℝ) : ∀ᵐ u ∂betaMeasure θ θ, u ∈ Ioo (0 : ℝ) 1 := by
  unfold betaMeasure
  apply (ae_withDensity_iff ((measurable_betaPDFReal θ θ).ennreal_ofReal)).2
  exact ae_of_all _ fun u hu => by
    by_contra h
    apply hu
    change ¬ (0 < u ∧ u < 1) at h
    simp only [betaPDFReal, ite_eq_right h, ENNReal.ofReal_zero]

/-- Bounded support makes the coordinate integrable even for singular endpoint densities. -/
lemma beta_integrable_id (θ : ℝ) (hθ : 0 < θ) :
    Integrable (fun u : ℝ => u) (betaMeasure θ θ) := by
  let := isProbabilityMeasureBeta hθ hθ
  apply (integrable_const (1 : ℝ)).mono' (by fun_prop)
  filter_upwards [beta_ae_mem θ] with u hu
  rw [Real.norm_eq_abs, abs_of_pos hu.1]
  exact le_of_lt hu.2

/-- Reflection invariance of Beta integration; no integrability premise is needed here. -/
lemma beta_integral_reflect (θ : ℝ) (f : ℝ → ℝ) :
    (∫ u, f (1 - u) ∂betaMeasure θ θ) = ∫ u, f u ∂betaMeasure θ θ := by
  have hpdf : Measurable (betaPDF θ θ) :=
    (measurable_betaPDFReal θ θ).ennreal_ofReal
  have htop : ∀ᵐ u ∂(volume : Measure ℝ), betaPDF θ θ u < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  unfold betaMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hpdf htop,
    integral_withDensity_eq_integral_toReal_smul hpdf htop]
  simpa only [betaPDF_reflect] using
    (integral_sub_left_eq_self (fun u : ℝ => (betaPDF θ θ u).toReal • f u) volume 1)

/-- The mean of a symmetric Beta distribution is one half. -/
lemma beta_mean (θ : ℝ) (hθ : 0 < θ) :
    (∫ u : ℝ, u ∂betaMeasure θ θ) = 1 / 2 := by
  let := isProbabilityMeasureBeta hθ hθ
  have h := beta_integral_reflect θ (fun u => u)
  rw [integral_sub (integrable_const (1 : ℝ)) (beta_integrable_id θ hθ),
    integral_const] at h
  simp only [probReal_univ, one_smul] at h
  linarith only [h]

end LaguerrePilot.Internal
