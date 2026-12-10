module

public import GLNSpde.Finite.Vandermonde
public import InterlacingDiffusions.Analysis.GaussianDeterminantPositive
public import InterlacingDiffusions.Geometry
import Mathlib.Tactic.Ring

/-! Positive-time normalization of the finite GL Doob kernel (25) in
increasing logarithmic coordinates. The density uses the actual ordered
Andréief identity at the pinned Interlacing Diffusions revision. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped BigOperators NNReal ENNReal

namespace GLNSpde

/-- The scalar kernel (24), including the Jacobian when exponentiating log
coordinates. -/
theorem glLognormalDensity_exp (θ : ℝ) (n : ℕ) (t : ℝ≥0) (x y : ℝ) :
    Real.exp y * glLognormalDensity θ n t (Real.exp x) (Real.exp y) =
      gaussianPDFReal (x + glLogDrift θ n * t) t y := by
  rw [← glLognormalWeighted_eq θ n (t : ℝ) (Real.exp x) (Real.exp_pos y)]
  unfold glLognormalWeighted gaussianPDFReal glLogGap
  rw [Real.log_exp, Real.log_exp]
  congr 2
  ring

private theorem exp_monomial_integrable (x : ℝ) (t : ℝ≥0) (ht : t ≠ 0) (j : ℕ) :
    Integrable (fun y => gaussianPDFReal x t y * Real.exp y ^ j) := by
  have h := integrable_exp_mul_gaussianReal (μ := x) (v := t) (j : ℝ)
  rw [gaussianReal_of_var_ne_zero x ht] at h
  have h' := (integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF x t) (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)).mp h
  simpa only [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg x t _),
    smul_eq_mul, Real.exp_nat_mul] using h'

private theorem integral_gaussian_exp_monomial (θ : ℝ) (n : ℕ) (t : ℝ≥0)
    (ht : t ≠ 0) (x : ℝ) (j : ℕ) :
    (∫ y, gaussianPDFReal (x + glLogDrift θ n * t) t y * Real.exp y ^ j) =
      Real.exp x ^ j * Real.exp (glPowerRate θ n j * t) := by
  let m := x + glLogDrift θ n * t
  have h := congrFun (mgf_fun_id_gaussianReal (μ := m) (v := t)) (j : ℝ)
  unfold mgf at h
  rw [integral_gaussianReal_eq_integral_smul ht] at h
  simp only [smul_eq_mul, Real.exp_nat_mul] at *
  rw [h, ← Real.exp_nat_mul, ← Real.exp_add, glPowerRate]
  congr 1
  dsimp only [m]
  rw [glLogDrift_eq]
  ring

/-- Vandermonde of the exponentiated row in increasing coordinates. -/
noncomputable def glLogVandermonde {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  vandermonde (fun i => Real.exp (x i))

/-- The unnormalized density from the determinant form of (25) in log
coordinates. -/
noncomputable def glLogDoobNumerator (θ : ℝ) {n : ℕ} (t : ℝ≥0)
    (x y : Fin n → ℝ) : ℝ :=
  determinantKernel (fun a b => gaussianPDFReal (a + glLogDrift θ n * t) t b) x y *
    glLogVandermonde y

private theorem det_exp_monomial_rows {n : ℕ} (y : Fin n → ℝ) :
    (Matrix.of (fun i j : Fin n => Real.exp (y j) ^ i.val)).det = glLogVandermonde y := by
  rw [← Matrix.det_transpose]
  rfl

theorem integrableOn_glLogDoobNumerator (θ : ℝ) {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ≥0} (ht : t ≠ 0) :
    IntegrableOn (glLogDoobNumerator θ t x) (strictChamber n) := by
  have h := integrableOn_ordered_andreief volume
    (fun i y => gaussianPDFReal (x i + glLogDrift θ n * t) t y)
    (fun j y => Real.exp y ^ j.val)
    (fun i j => exp_monomial_integrable (x i + glLogDrift θ n * t) t ht j.val)
  unfold glLogDoobNumerator determinantKernel
  rw [volume_pi]
  simpa only [det_exp_monomial_rows] using h

/-- The ordered integral in (25) has the actual mass `exp (λ_N t) Δ(x)`. -/
theorem integral_glLogDoobNumerator (θ : ℝ) {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ≥0} (ht : t ≠ 0) :
    (∫ y : Fin n → ℝ in strictChamber n, glLogDoobNumerator θ t x y) =
      Real.exp (glVandermondeRate θ n * t) * glLogVandermonde x := by
  have h := integral_ordered_andreief volume
    (fun i y => gaussianPDFReal (x i + glLogDrift θ n * t) t y)
    (fun j y => Real.exp y ^ j.val)
    (fun i j => exp_monomial_integrable (x i + glLogDrift θ n * t) t ht j.val)
  have ht' : (Matrix.of (fun i j : Fin n =>
        ∫ u, gaussianPDFReal (x i + glLogDrift θ n * t) t u * Real.exp u ^ j.val)).det =
      Real.exp (glVandermondeRate θ n * t) * glLogVandermonde x := by
    simp_rw [integral_gaussian_exp_monomial θ n t ht]
    exact det_glGeometric_power_moments θ n t (fun i => Real.exp (x i))
  rw [ht'] at h
  simpa only [det_exp_monomial_rows, determinantKernel, glLogDoobNumerator, volume_pi] using h

/-- Normalized strict-chamber density in logarithmic coordinates. -/
noncomputable def glLogDoobDensity (θ : ℝ) {n : ℕ} (t : ℝ≥0)
    (x y : Fin n → ℝ) : ℝ :=
  (Real.exp (glVandermondeRate θ n * t) * glLogVandermonde x)⁻¹ *
    glLogDoobNumerator θ t x y

theorem glLogDoobDensity_pos (θ : ℝ) {n : ℕ} (x y : Fin n → ℝ)
    {t : ℝ≥0} (ht : t ≠ 0) (hx : StrictMono x) (hy : StrictMono y) :
    0 < glLogDoobDensity θ t x y := by
  have hx' : StrictMono (fun i => x i + glLogDrift θ n * t) :=
    fun _ _ hij => add_lt_add_left (hx hij) _
  have hVx := vandermonde_pos (Real.exp_strictMono.comp hx)
  have hVy := vandermonde_pos (Real.exp_strictMono.comp hy)
  have hd := gaussian_determinant_pos _ y ht hx' hy
  unfold glLogDoobDensity glLogDoobNumerator
  apply mul_pos (inv_pos.mpr (mul_pos (Real.exp_pos _) hVx))
  exact mul_pos hd hVy

theorem integral_glLogDoobDensity_eq_one (θ : ℝ) {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ≥0} (ht : t ≠ 0) (hx : StrictMono x) :
    (∫ y : Fin n → ℝ in strictChamber n, glLogDoobDensity θ t x y) = 1 := by
  unfold glLogDoobDensity
  rw [integral_const_mul, integral_glLogDoobNumerator θ x ht]
  exact inv_mul_cancel₀ (mul_pos (Real.exp_pos _) (vandermonde_pos (Real.exp_strictMono.comp hx))).ne'

end GLNSpde
