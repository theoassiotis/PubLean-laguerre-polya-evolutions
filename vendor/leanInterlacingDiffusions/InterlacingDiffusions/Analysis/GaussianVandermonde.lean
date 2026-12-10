module

public import InterlacingDiffusions.Analysis.IidVandermonde
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! Actual Gaussian moment determinants and unrestricted Vandermonde averages.
Mathlib's nonnegative parameter is the variance: the density exponent is
`-(y - x)^2 / (2 * v)`. No killed-kernel or stochastic identification is asserted. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace InterlacingDiffusions

/-- Every real Gaussian law, including the zero-variance Dirac law, has
integrable powers of every natural order. -/
theorem integrable_pow_gaussianReal (m : ℝ) (v : ℝ≥0) (k : ℕ) :
    Integrable (fun t : ℝ => t ^ k) (gaussianReal m v) := by
  have hp : MemLp (id : ℝ → ℝ) (k : ℝ≥0∞) (gaussianReal m v) :=
    memLp_id_gaussianReal' _ (by simp)
  have hi : Integrable (fun t : ℝ => ‖t‖ ^ k) (gaussianReal m v) :=
    hp.integrable_norm_pow'
  apply (integrable_norm_iff (show AEStronglyMeasurable (fun t : ℝ => t ^ k)
    (gaussianReal m v) by fun_prop)).mp
  simpa only [norm_pow] using hi

/-- Gaussian density times any natural power is integrable for positive
variance, with respect to ordinary real Lebesgue measure. -/
theorem integrable_gaussianPDFReal_mul_pow (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (k : ℕ) :
    Integrable (fun t : ℝ => gaussianPDFReal m v t * t ^ k) volume := by
  have hi := integrable_pow_gaussianReal m v k
  rw [gaussianReal_of_var_ne_zero m hv] at hi
  have hi' := (integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF m v) (ae_of_all _ (fun _ => gaussianPDF_lt_top))).mp hi
  simpa only [toReal_gaussianPDF, smul_eq_mul] using hi'

/-- Actual Gaussian density moments equal translated moments of the centered
Gaussian law. -/
theorem integral_gaussianPDFReal_mul_pow (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (k : ℕ) :
    (∫ t : ℝ, gaussianPDFReal m v t * t ^ k) =
      ∫ t : ℝ, (m + t) ^ k ∂gaussianReal 0 v := by
  change (∫ t : ℝ, gaussianPDFReal m v t • t ^ k) = _
  rw [← integral_gaussianReal_eq_integral_smul hv]
  have hmap : (gaussianReal 0 v).map (fun t => m + t) = gaussianReal m v := by
    simpa using (gaussianReal_map_const_add (μ := 0) (v := v) m)
  rw [← hmap, integral_map (by fun_prop) (by fun_prop)]

/-- The determinant of actual Gaussian density moments is the Vandermonde,
with variance equal to the standard Brownian time parameter. -/
theorem det_gaussianPDFReal_moments {n : ℕ} (x : Fin n → ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) :
    (Matrix.of (fun i j : Fin n =>
      ∫ t : ℝ, gaussianPDFReal (x i) v t * t ^ j.val)).det = vandermonde x := by
  simp_rw [integral_gaussianPDFReal_mul_pow _ hv]
  exact det_integral_shift_powers (gaussianReal 0 v) x
    (fun k _ => integrable_pow_gaussianReal 0 v k)

/-- Actual integrability under independent centered Gaussian increments. -/
theorem integrable_vandermonde_gaussian {n : ℕ} (x : Fin n → ℝ) (v : ℝ≥0) :
    Integrable (fun y : Fin n → ℝ => vandermonde (fun i => x i + y i))
      (Measure.pi (fun _ : Fin n => gaussianReal 0 v)) :=
  integrable_vandermonde_iid (gaussianReal 0 v) x
    (fun k _ => integrable_pow_gaussianReal 0 v k)

/-- Unrestricted Vandermonde expectation under independent centered Gaussian
increments, including variance zero. -/
theorem integral_vandermonde_gaussian {n : ℕ} (x : Fin n → ℝ) (v : ℝ≥0) :
    (∫ y : Fin n → ℝ, vandermonde (fun i => x i + y i)
      ∂Measure.pi (fun _ : Fin n => gaussianReal 0 v)) = vandermonde x :=
  integral_vandermonde_iid (gaussianReal 0 v) x
    (fun k _ => integrable_pow_gaussianReal 0 v k)

end InterlacingDiffusions
