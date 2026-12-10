module

public import HuaPickrell.ScalarGaugeLaw
public import InterlacingDiffusions.Analysis.GaussianDeterminantPositive
import Mathlib.Tactic

/-! Gaussian lower comparisons for the actual affine scalar kernels.
The baseline is the physical sinh image of variance-2t Brownian motion.
Its strictly positive finite determinants retain the strict total positivity
input used in the source proof of Proposition 4.4. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators

namespace HuaPickrell.ScalarGauge

theorem primitive_one_zero (y : ℝ) : primitive 1 0 y = 0 := by
  simp [primitive]

theorem potential_one_zero (y : ℝ) : potential 1 0 y = 0 := by
  simp [potential, beta, betaDerivative]

theorem bridgeExpectation_zero (t : Time) (x y : ℝ) :
    bridgeExpectation (fun _ => 0) t x y = 1 := by
  simp [bridgeExpectation, bridgeWeight, bridgeEnergy]

/-- The affine drift x produces exactly the sinh image of free additive Brownian motion. -/
theorem density_one_zero (t : Time) (x y : ℝ) :
    density 1 0 t x y =
      heatDensity t (Real.arsinh x) (Real.arsinh y) / Real.cosh (Real.arsinh y) := by
  simp only [density, additiveDensity, primitive_one_zero, sub_self, Real.exp_zero,
    one_mul, show potential 1 0 = fun _ => 0 from funext potential_one_zero,
    bridgeExpectation_zero, mul_one]

/-- Bounded potential gives a pointwise Gaussian lower bound with the exact endpoint gauge. -/
theorem density_lower_gaussian (c d : ℝ) {t : Time} (ht : 0 < t) (x y : ℝ) :
    Real.exp (primitive c d (Real.arsinh y) - primitive c d (Real.arsinh x) -
      (t : ℝ) * potentialBound c d) * density 1 0 t x y ≤ density c d t x y := by
  have h := (bridgeExpectation_bounds (potential c d) (continuous_potential c d)
    (abs_potential_le c d) t (Real.arsinh x) (Real.arsinh y)).1
  have hmul := mul_le_mul_of_nonneg_left h
    (mul_nonneg (Real.exp_nonneg
      (primitive c d (Real.arsinh y) - primitive c d (Real.arsinh x)))
      (heatDensity_pos ht (Real.arsinh x) (Real.arsinh y)).le)
  have hdiv := div_le_div_of_nonneg_right hmul (Real.cosh_pos (Real.arsinh y)).le
  rw [density_one_zero, Real.exp_sub] at ⊢
  change _ ≤ (Real.exp _ * heatDensity _ _ _ * bridgeExpectation _ _ _ _) / _
  convert hdiv using 1
  simp only [Real.exp_neg, neg_mul, div_eq_mul_inv]
  ring

/-- The same lower bound as an inequality of the actual physical transition measures. -/
theorem kernel_lower_gaussian (c d : ℝ) {t : Time} (ht : 0 < t) (x : ℝ) :
    volume.withDensity (fun y => ENNReal.ofReal
      (Real.exp (primitive c d (Real.arsinh y) - primitive c d (Real.arsinh x) -
        (t : ℝ) * potentialBound c d) * density 1 0 t x y)) ≤
      (ScalarEndpoint.semigroup c d).kernel t x := by
  rw [affine_kernel_eq_density c d t ht x]
  exact withDensity_mono (Eventually.of_forall fun y =>
    ENNReal.ofReal_le_ofReal (density_lower_gaussian c d ht x y))

/-- Exact positive column Jacobians transport the Gaussian determinant. -/
theorem baseline_determinant_eq {n : ℕ} (t : Time) (x y : Fin n → ℝ) :
    InterlacingDiffusions.determinantKernel (density 1 0 t) x y =
      (∏ j, (Real.cosh (Real.arsinh (y j)))⁻¹) *
        InterlacingDiffusions.determinantKernel
          (fun a b => gaussianPDFReal a (2 * t) b)
          (fun i => Real.arsinh (x i)) (fun j => Real.arsinh (y j)) := by
  unfold InterlacingDiffusions.determinantKernel
  have hm : Matrix.of (fun i j => density 1 0 t (x i) (y j)) =
      Matrix.of (fun i j => (Real.cosh (Real.arsinh (y j)))⁻¹ *
        gaussianPDFReal (Real.arsinh (x i)) (2 * t) (Real.arsinh (y j))) := by
    ext i j
    rw [Matrix.of_apply, Matrix.of_apply, density_one_zero]
    simp only [heatDensity, div_eq_mul_inv, mul_comm]
  rw [hm]
  exact Matrix.det_mul_row (fun j => (Real.cosh (Real.arsinh (y j)))⁻¹)
    (Matrix.of fun i j => gaussianPDFReal (Real.arsinh (x i)) (2 * t) (Real.arsinh (y j)))

/-- Strictly ordered physical endpoints have a strictly positive baseline determinant. -/
theorem baseline_determinant_pos {n : ℕ} {t : Time} (ht : 0 < t)
    (x y : Fin n → ℝ) (hx : StrictMono x) (hy : StrictMono y) :
    0 < InterlacingDiffusions.determinantKernel (density 1 0 t) x y := by
  rw [baseline_determinant_eq]
  exact mul_pos (Finset.prod_pos fun j _ => inv_pos.mpr (Real.cosh_pos _))
    (InterlacingDiffusions.gaussian_determinant_pos _ _
      (mul_pos (by norm_num) ht).ne'
      (Real.arsinh_strictMono.comp hx) (Real.arsinh_strictMono.comp hy))

/-- Coordinatewise lower comparisons tensorize before any killing or determinant operation. -/
theorem product_density_lower_gaussian {n : ℕ} (c d : ℝ) {t : Time} (ht : 0 < t)
    (x y : Fin n → ℝ) :
    Real.exp ((∑ i, primitive c d (Real.arsinh (y i))) -
      (∑ i, primitive c d (Real.arsinh (x i))) -
      (n : ℝ) * (t : ℝ) * potentialBound c d) *
        (∏ i, density 1 0 t (x i) (y i)) ≤
      ∏ i, density c d t (x i) (y i) := by
  have h := Finset.prod_le_prod₀
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) =>
      mul_nonneg (Real.exp_nonneg _) (density_pos 1 0 ht (x i) (y i)).le)
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => density_lower_gaussian c d ht (x i) (y i))
  rw [Finset.prod_mul_distrib, ← Real.exp_sum] at h
  convert h using 1
  congr 2
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

end HuaPickrell.ScalarGauge
