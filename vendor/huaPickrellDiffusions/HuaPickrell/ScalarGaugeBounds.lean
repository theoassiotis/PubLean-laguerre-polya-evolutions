module

public import HuaPickrell.ScalarGauge
import Mathlib.Tactic

/-! Fixed-time Gaussian bounds for the scalar gauge densities. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace HuaPickrell.ScalarGauge

/-- The normalizing prefactor of the additive Gaussian of variance 2t. -/
def heatPrefactor (t : Time) : ℝ := (Real.sqrt (4 * Real.pi * (t : ℝ)))⁻¹

def densityEnvelopeConstant (c d : ℝ) (t : Time) : ℝ :=
  heatPrefactor t * Real.exp
    ((t : ℝ) * potentialBound c d + 2 * (t : ℝ) * (driftBound c d / 2) ^ 2)

theorem densityEnvelopeConstant_nonneg (c d : ℝ) (t : Time) :
    0 ≤ densityEnvelopeConstant c d t := by
  unfold densityEnvelopeConstant heatPrefactor
  positivity

theorem complete_square_gaussian {τ : ℝ} (hτ : 0 < τ) (L z : ℝ) :
    L * |z| - z ^ 2 / (4 * τ) ≤ 2 * τ * L ^ 2 - z ^ 2 / (8 * τ) := by
  apply le_of_mul_le_mul_right (a := (8 * τ)) ?_ (by positivity)
  have h4 : (4 * τ) ≠ 0 := by positivity
  have h8 : (8 * τ) ≠ 0 := by positivity
  have hterm : z ^ 2 / (4 * τ) * (8 * τ) = 2 * z ^ 2 := by
    rw [show (8 * τ) = (4 * τ) * 2 by ring, ← mul_assoc, div_mul_cancel₀ _ h4, mul_comm]
  rw [sub_mul, sub_mul, hterm, div_mul_cancel₀ _ h8]
  nlinarith only [sq_nonneg (|z| - 4 * τ * L), sq_abs z]

/-- The gauged Gaussian factor together with the maximal potential weight. -/
theorem gaugeGaussian_bound (c d : ℝ) {t : Time} (ht : 0 < t) (x y : ℝ) :
    Real.exp (primitive c d y - primitive c d x) * heatDensity t x y *
        Real.exp ((t : ℝ) * potentialBound c d) ≤
      densityEnvelopeConstant c d t * Real.exp (-(y - x) ^ 2 / (8 * (t : ℝ))) := by
  let τ : ℝ := t
  let L := driftBound c d / 2
  let C := potentialBound c d
  have hτ : 0 < τ := ht
  have hB : primitive c d y - primitive c d x ≤ L * |y - x| :=
    (le_abs_self _).trans (abs_primitive_sub_le c d x y)
  have hdiff :
      primitive c d y - primitive c d x - (y - x) ^ 2 / (4 * τ) ≤
        2 * τ * L ^ 2 - (y - x) ^ 2 / (8 * τ) :=
    (sub_le_sub_right hB _).trans (complete_square_gaussian hτ L (y - x))
  have hK : 0 ≤ heatPrefactor t := inv_nonneg.mpr (Real.sqrt_nonneg _)
  calc
    _ = heatPrefactor t * Real.exp
        ((primitive c d y - primitive c d x) + (-(y - x) ^ 2 / (4 * τ)) + τ * C) := by
      rw [heatDensity_formula, Real.exp_add, Real.exp_add]
      change Real.exp _ * (heatPrefactor t * Real.exp (-(y - x) ^ 2 / (4 * τ))) *
        Real.exp (τ * C) = _
      ring
    _ ≤ heatPrefactor t * Real.exp ((τ * C + 2 * τ * L ^ 2) + (-(y - x) ^ 2 / (8 * τ))) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK
      convert add_le_add_right hdiff (τ * C) using 1 <;> ring
    _ = _ := by
      rw [Real.exp_add]
      change _ = heatPrefactor t * Real.exp (τ * C + 2 * τ * L ^ 2) *
        Real.exp (-(y - x) ^ 2 / (8 * τ))
      ring

/-- A tail bound at fixed positive time, uniform in both Lamperti endpoints. -/
theorem additiveDensity_gaussian_bound (c d : ℝ) {t : Time} (ht : 0 < t) (x y : ℝ) :
    additiveDensity c d t x y ≤ densityEnvelopeConstant c d t *
      Real.exp (-(y - x) ^ 2 / (8 * (t : ℝ))) := by
  have h := (bridgeExpectation_bounds _ (continuous_potential c d)
    (abs_potential_le c d) t x y).2
  exact (mul_le_mul_of_nonneg_left h
    (mul_nonneg (Real.exp_nonneg _) (heatDensity_pos ht _ _).le)).trans
    (gaugeGaussian_bound c d ht x y)

theorem density_gaussian_bound (c d : ℝ) {t : Time} (ht : 0 < t) (x y : ℝ) :
    density c d t x y ≤
      densityEnvelopeConstant c d t *
        Real.exp (-(Real.arsinh y - Real.arsinh x) ^ 2 / (8 * (t : ℝ))) /
          Real.cosh (Real.arsinh y) :=
  div_le_div_of_nonneg_right (additiveDensity_gaussian_bound c d ht _ _)
    (Real.cosh_pos _).le

/-- Every fixed positive-time scalar gauge density is globally bounded. -/
theorem density_uniform_bound (c d : ℝ) {t : Time} (ht : 0 < t) (x y : ℝ) :
    density c d t x y ≤ densityEnvelopeConstant c d t := by
  refine (density_gaussian_bound c d ht x y).trans ?_
  apply (div_le_iff₀ (Real.cosh_pos _)).mpr
  refine (mul_le_of_le_one_right (densityEnvelopeConstant_nonneg c d t) ?_).trans
    (le_mul_of_one_le_right (densityEnvelopeConstant_nonneg c d t) (Real.one_le_cosh _))
  exact Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))

private theorem integrable_gaussianTail (t : Time) (ht : 0 < t) (x : ℝ) :
    Integrable (fun y => Real.exp (-(y - x) ^ 2 / (8 * (t : ℝ)))) volume := by
  have h := (integrable_gaussianPDFReal x (4 * t)).const_mul
    (Real.sqrt (8 * Real.pi * (t : ℝ)))
  convert h using 1
  funext y
  rw [gaussianPDFReal]
  push_cast
  rw [show (2 : ℝ) * Real.pi * (4 * (t : ℝ)) = 8 * Real.pi * (t : ℝ) by ring,
    show (2 : ℝ) * (4 * (t : ℝ)) = 8 * (t : ℝ) by ring, ← mul_assoc,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (by have : (0 : ℝ) < t := ht; positivity)).ne', one_mul]

theorem integrable_additiveDensity (c d : ℝ) {t : Time} (ht : 0 < t) (x : ℝ) :
    Integrable (additiveDensity c d t x) volume := by
  apply ((integrable_gaussianTail t ht x).const_mul (densityEnvelopeConstant c d t)).mono'
  · exact ((continuous_additiveDensity c d t).comp
      (continuous_const.prodMk continuous_id : Continuous (fun y : ℝ => (x, y)))).aestronglyMeasurable
  · exact Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (additiveDensity_pos c d ht x y).le]
      exact additiveDensity_gaussian_bound c d ht x y

/-- Transport of an integrable function by the inverse Lamperti Jacobian. -/
theorem integrable_arsinh_jacobian {f : ℝ → ℝ} (hf : Integrable f volume) :
    Integrable (fun y => f (Real.arsinh y) / Real.cosh (Real.arsinh y)) volume := by
  have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun y _ => (hasDerivAt_arsinh_jacobian y).hasDerivWithinAt)
    Real.arsinh_strictMono.injective.injOn f).mp hf.integrableOn
  rw [integrableOn_univ] at h
  have he : (fun y => |(Real.cosh (Real.arsinh y))⁻¹| • f (Real.arsinh y)) =
      (fun y => f (Real.arsinh y) / Real.cosh (Real.arsinh y)) := by
    funext y
    rw [abs_of_nonneg (inv_nonneg.mpr (Real.cosh_pos _).le), smul_eq_mul, div_eq_mul_inv, mul_comm]
  exact he ▸ h

theorem integrable_density (c d : ℝ) {t : Time} (ht : 0 < t) (x : ℝ) :
    Integrable (density c d t x) volume :=
  integrable_arsinh_jacobian (integrable_additiveDensity c d ht (Real.arsinh x))

end HuaPickrell.ScalarGauge
