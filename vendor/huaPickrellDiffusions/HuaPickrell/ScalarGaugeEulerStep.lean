module

public import HuaPickrell.SDE
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

/-! Exact likelihoods for Gaussian Euler steps. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace HuaPickrell.ScalarGaugeEuler

/-- The density of a mean shift by h*b relative to the variance-2h Gaussian law. -/
noncomputable def stepLikelihood (b : ℝ) (h : Time) (x y : ℝ) : ℝ :=
  Real.exp (b * (y - x) / 2 - (h : ℝ) * b ^ 2 / 4)

theorem continuous_stepLikelihood_fixed (b : ℝ) (h : Time) (x : ℝ) :
    Continuous (stepLikelihood b h x) := by
  unfold stepLikelihood
  fun_prop

theorem continuous_stepLikelihood (h : Time) :
    Continuous (fun z : ℝ × ℝ × ℝ => stepLikelihood z.1 h z.2.1 z.2.2) := by
  unfold stepLikelihood
  fun_prop

theorem stepLikelihood_pos (b : ℝ) (h : Time) (x y : ℝ) : 0 < stepLikelihood b h x y :=
  Real.exp_pos _

theorem gaussianPDFReal_driftStep (b : ℝ) (h : Time) (hh : 0 < h) (x y : ℝ) :
    gaussianPDFReal (x + (h : ℝ) * b) (2 * h) y =
      stepLikelihood b h x y * gaussianPDFReal x (2 * h) y := by
  have h0 : (h : ℝ) ≠ 0 := (show 0 < (h : ℝ) from hh).ne'
  unfold gaussianPDFReal stepLikelihood
  norm_num only [NNReal.coe_mul, NNReal.coe_ofNat]
  rw [show -(y - (x + (h : ℝ) * b)) ^ 2 / (2 * (2 * (h : ℝ))) =
      (b * (y - x) / 2 - (h : ℝ) * b ^ 2 / 4) + (-(y - x) ^ 2 / (2 * (2 * (h : ℝ)))) by
    field_simp [h0]
    ring, Real.exp_add]
  ring

theorem gaussianReal_withDensity_stepLikelihood (b : ℝ) (h : Time) (hh : 0 < h) (x : ℝ) :
    (gaussianReal x (2 * h)).withDensity (fun y => ENNReal.ofReal (stepLikelihood b h x y)) =
      gaussianReal (x + (h : ℝ) * b) (2 * h) := by
  have hv : (2 : Time) * h ≠ 0 := (mul_pos (by norm_num) hh).ne'
  rw [gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hv,
    ← withDensity_mul _ (measurable_gaussianPDF _ _)
      ((continuous_stepLikelihood_fixed b h x).measurable.ennreal_ofReal)]
  congr 1
  funext y
  change gaussianPDF x (2 * h) y * ENNReal.ofReal (stepLikelihood b h x y) = _
  unfold gaussianPDF
  rw [gaussianPDFReal_driftStep b h hh x y, ENNReal.ofReal_mul (stepLikelihood_pos b h x y).le]
  exact mul_comm _ _

theorem lintegral_stepLikelihood_mul (b : ℝ) (h : Time) (hh : 0 < h) (x : ℝ)
    (f : ℝ → ℝ≥0∞) :
    (∫⁻ y, ENNReal.ofReal (stepLikelihood b h x y) * f y ∂gaussianReal x (2 * h)) =
      ∫⁻ y, f y ∂gaussianReal (x + (h : ℝ) * b) (2 * h) := by
  rw [← gaussianReal_withDensity_stepLikelihood b h hh x]
  simpa only [Pi.mul_apply] using (lintegral_withDensity_eq_lintegral_mul_non_measurable
    (gaussianReal x (2 * h)) ((continuous_stepLikelihood_fixed b h x).measurable.ennreal_ofReal)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f).symm

theorem stepLikelihood_sq (b : ℝ) (h : Time) (x y : ℝ) :
    stepLikelihood b h x y ^ 2 = Real.exp ((h : ℝ) * b ^ 2 / 2) * stepLikelihood (2 * b) h x y := by
  unfold stepLikelihood
  rw [pow_two, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- The exact one-step squared likelihood moment. -/
theorem lintegral_stepLikelihood_sq (b : ℝ) (h : Time) (hh : 0 < h) (x : ℝ) :
    (∫⁻ y, (ENNReal.ofReal (stepLikelihood b h x y)) ^ 2 ∂gaussianReal x (2 * h)) =
      ENNReal.ofReal (Real.exp ((h : ℝ) * b ^ 2 / 2)) := by
  have hPoint (y : ℝ) : (ENNReal.ofReal (stepLikelihood b h x y)) ^ 2 =
      ENNReal.ofReal (Real.exp ((h : ℝ) * b ^ 2 / 2)) *
        ENNReal.ofReal (stepLikelihood (2 * b) h x y) := by
    rw [← ENNReal.ofReal_pow (stepLikelihood_pos b h x y).le, stepLikelihood_sq,
      ENNReal.ofReal_mul (Real.exp_pos _).le]
  simp_rw [hPoint]
  rw [lintegral_const_mul _ ((continuous_stepLikelihood_fixed (2 * b) h x).measurable.ennreal_ofReal)]
  have he := lintegral_stepLikelihood_mul (2 * b) h hh x (fun _ => 1)
  simp only [mul_one, lintegral_const, measure_univ] at he
  rw [he, mul_one]

theorem lintegral_centered_stepLikelihood_mul (b : ℝ) (h : Time) (hh : 0 < h) (x : ℝ)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y, ENNReal.ofReal (stepLikelihood b h x (x + y)) * f (x + y) ∂gaussianReal 0 (2 * h)) =
      ∫⁻ y, f (x + (h : ℝ) * b + y) ∂gaussianReal 0 (2 * h) := by
  have ht (c : ℝ) : (gaussianReal 0 (2 * h)).map (c + ·) = gaussianReal c (2 * h) := by
    simpa only [zero_add] using gaussianReal_map_const_add (μ := 0) (v := 2 * h) c
  calc
    _ = ∫⁻ y, ENNReal.ofReal (stepLikelihood b h x y) * f y ∂gaussianReal x (2 * h) := by
      rw [← ht x]
      exact (lintegral_map (((continuous_stepLikelihood_fixed b h x).measurable.ennreal_ofReal).mul hf)
        (show Measurable (fun y : ℝ => x + y) from measurable_const.add measurable_id)).symm
    _ = ∫⁻ y, f y ∂gaussianReal (x + (h : ℝ) * b) (2 * h) := lintegral_stepLikelihood_mul b h hh x f
    _ = _ := by
      rw [← ht _]
      exact lintegral_map hf (show Measurable (fun y : ℝ => x + (h : ℝ) * b + y) from
        measurable_const.add measurable_id)

theorem lintegral_centered_stepLikelihood_sq (b : ℝ) (h : Time) (hh : 0 < h) (x : ℝ) :
    (∫⁻ y, (ENNReal.ofReal (stepLikelihood b h x (x + y))) ^ 2 ∂gaussianReal 0 (2 * h)) =
      ENNReal.ofReal (Real.exp ((h : ℝ) * b ^ 2 / 2)) := by
  have ht : (gaussianReal 0 (2 * h)).map (x + ·) = gaussianReal x (2 * h) := by
    simpa only [zero_add] using gaussianReal_map_const_add (μ := 0) (v := 2 * h) x
  rw [← lintegral_stepLikelihood_sq b h hh x, ← ht]
  exact (lintegral_map (((continuous_stepLikelihood_fixed b h x).measurable.ennreal_ofReal).pow_const 2)
    (show Measurable (fun y : ℝ => x + y) from measurable_const.add measurable_id)).symm

end HuaPickrell.ScalarGaugeEuler
