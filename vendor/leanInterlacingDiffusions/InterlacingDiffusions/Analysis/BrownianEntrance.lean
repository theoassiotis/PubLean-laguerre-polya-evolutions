module

public import InterlacingDiffusions.Analysis.GaussianEntrance
public import InterlacingDiffusions.Kernel.GaussianKM
public import InterlacingDiffusions.Kernel.DensityComposition







@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Polynomial Finset
open scoped NNReal ENNReal

namespace InterlacingDiffusions

/-- The actual Brownian Vandermonde-square normalizing constant. -/
def brownianEntranceNormalizer (n : ℕ) (v : ℝ≥0) : ℝ :=
  ∏ k : Fin n, (k.val.factorial : ℝ) * (v : ℝ) ^ k.val

/-- The unnormalized printed Brownian polynomial ensemble density. -/
def brownianEntranceWeight (n : ℕ) (v : ℝ≥0) (y : Fin n → ℝ) : ℝ :=
  vandermonde y ^ 2 * ∏ i, gaussianPDFReal 0 v (y i)

/-- The corrected Brownian density, relative to ordinary Lebesgue measure on
the ordered chamber. -/
def brownianEntranceDensity (n : ℕ) (v : ℝ≥0) (y : Fin n → ℝ) : ℝ :=
  brownianEntranceWeight n v y / brownianEntranceNormalizer n v

theorem brownianEntranceNormalizer_pos (n : ℕ) {v : ℝ≥0} (hv : v ≠ 0) :
    0 < brownianEntranceNormalizer n v := by
  apply Finset.prod_pos
  intro k hk
  exact mul_pos (by exact_mod_cast k.val.factorial_pos) (pow_pos (by positivity) _)

theorem brownianEntranceWeight_nonneg (n : ℕ) (v : ℝ≥0) (y : Fin n → ℝ) :
    0 ≤ brownianEntranceWeight n v y :=
  mul_nonneg (sq_nonneg _) (Finset.prod_nonneg (fun _i _ => gaussianPDFReal_nonneg _ _ _))

theorem brownianEntranceDensity_nonneg (n : ℕ) {v : ℝ≥0} (hv : v ≠ 0) (y : Fin n → ℝ) :
    0 ≤ brownianEntranceDensity n v y :=
  div_nonneg (brownianEntranceWeight_nonneg n v y) (brownianEntranceNormalizer_pos n hv).le

set_option backward.isDefEq.respectTransparency false in
private theorem det_pdf_monomials {n : ℕ} (v : ℝ≥0) (y : Fin n → ℝ) :
    (Matrix.of (fun i j : Fin n => gaussianPDFReal 0 v (y j) * (y j) ^ i.val)).det =
      (∏ i, gaussianPDFReal 0 v (y i)) * vandermonde y := by
  have h := Matrix.det_mul_row (fun j : Fin n => gaussianPDFReal 0 v (y j))
    (Matrix.of (fun i j : Fin n => y j ^ i.val))
  simp only [Matrix.of_apply] at h
  rw [h]
  congr 1
  rw [← Matrix.det_transpose]
  rfl

private theorem det_plain_monomials {n : ℕ} (y : Fin n → ℝ) :
    (Matrix.of (fun i j : Fin n => (y j) ^ i.val)).det = vandermonde y := by
  rw [← Matrix.det_transpose]
  rfl

private theorem entrance_weight_det_product (n : ℕ) (v : ℝ≥0) (y : Fin n → ℝ) :
    (Matrix.of (fun i j : Fin n => gaussianPDFReal 0 v (y j) * (y j) ^ i.val)).det *
      (Matrix.of (fun i j : Fin n => (y j) ^ i.val)).det = brownianEntranceWeight n v y := by
  rw [det_pdf_monomials, det_plain_monomials, brownianEntranceWeight]
  ring

private theorem integrable_pdf_monomial_pair {n : ℕ} {v : ℝ≥0} (hv : v ≠ 0)
    (i j : Fin n) :
    Integrable (fun t : ℝ => (gaussianPDFReal 0 v t * t ^ i.val) * t ^ j.val) volume := by
  simpa only [mul_assoc, ← pow_add] using
    integrable_gaussianPDFReal_mul_pow 0 hv (i.val + j.val)

/-- Actual Lebesgue integrability of the unnormalized density. -/
theorem integrable_brownianEntranceWeight (n : ℕ) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (brownianEntranceWeight n v) volume := by
  have h := integrable_andreief volume
    (fun i : Fin n => fun t : ℝ => gaussianPDFReal 0 v t * t ^ i.val)
    (fun j : Fin n => fun t : ℝ => t ^ j.val)
    (integrable_pdf_monomial_pair hv)
  simpa only [entrance_weight_det_product, volume_pi] using h

/-- The actual ordered Lebesgue integral is the corrected normalizer. -/
theorem integral_brownianEntranceWeight (n : ℕ) {v : ℝ≥0} (hv : v ≠ 0) :
    (∫ y : Fin n → ℝ in strictChamber n, brownianEntranceWeight n v y) =
      brownianEntranceNormalizer n v := by
  have h := integral_ordered_andreief volume
    (fun i : Fin n => fun t : ℝ => gaussianPDFReal 0 v t * t ^ i.val)
    (fun j : Fin n => fun t : ℝ => t ^ j.val)
    (integrable_pdf_monomial_pair hv)
  have hmom (i j : Fin n) :
      (∫ t : ℝ, (gaussianPDFReal 0 v t * t ^ i.val) * t ^ j.val) =
        ∫ t : ℝ, t ^ (i.val + j.val) ∂gaussianReal 0 v := by
    simp_rw [mul_assoc, ← pow_add]
    change (∫ t : ℝ, gaussianPDFReal 0 v t • t ^ (i.val + j.val)) = _
    exact (integral_gaussianReal_eq_integral_smul hv).symm
  simp_rw [hmom] at h
  rw [det_gaussian_hankel_moments n hv] at h
  simpa only [entrance_weight_det_product, volume_pi, brownianEntranceNormalizer] using h

/-- The corrected real density is integrable, even on full coordinate space. -/
theorem integrable_brownianEntranceDensity (n : ℕ) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (brownianEntranceDensity n v) volume :=
  (integrable_brownianEntranceWeight n hv).div_const _

/-- The corrected printed density has exactly mass one on the actual chamber. -/
theorem integral_brownianEntranceDensity (n : ℕ) {v : ℝ≥0} (hv : v ≠ 0) :
    (∫ y : Fin n → ℝ in strictChamber n, brownianEntranceDensity n v y) = 1 := by
  unfold brownianEntranceDensity
  rw [integral_div, integral_brownianEntranceWeight n hv,
    div_self (brownianEntranceNormalizer_pos n hv).ne']

/-- Literal Gaussian-factor form of the corrected printed density.
The square-root power is `(2 * π * v)^(-n/2)`. -/
theorem brownianEntranceDensity_exp (n : ℕ) (v : ℝ≥0) (y : Fin n → ℝ) :
    brownianEntranceDensity n v y =
      vandermonde y ^ 2 / brownianEntranceNormalizer n v *
        ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹) ^ n *
          Real.exp (-(∑ i, (y i) ^ 2) / (2 * (v : ℝ))) := by
  have hprod : (∏ i, gaussianPDFReal 0 v (y i)) =
      ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹) ^ n *
        Real.exp (-(∑ i, (y i) ^ 2) / (2 * (v : ℝ))) := by
    simp only [gaussianPDFReal, sub_zero, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
    congr 2
    rw [← Finset.sum_div, ← Finset.sum_neg_distrib]
  rw [brownianEntranceDensity, brownianEntranceWeight, hprod]
  ring

/-- Literal real-power Gaussian-factor form, with the corrected factorial
product retained in the denominator. -/
theorem brownianEntranceDensity_rpow (n : ℕ) {v : ℝ≥0} (hv : v ≠ 0) (y : Fin n → ℝ) :
    brownianEntranceDensity n v y =
      vandermonde y ^ 2 / (∏ k : Fin n, (k.val.factorial : ℝ) * (v : ℝ) ^ k.val) *
        (2 * Real.pi * (v : ℝ)) ^ (-(n : ℝ) / 2) *
          Real.exp (-(∑ i, (y i) ^ 2) / (2 * (v : ℝ))) := by
  rw [brownianEntranceDensity_exp]
  have hpow : ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹) ^ n =
      (2 * Real.pi * (v : ℝ)) ^ (-(n : ℝ) / 2) := by
    have ha : 0 ≤ 2 * Real.pi * (v : ℝ) := by positivity
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ha, ← Real.rpow_natCast,
      ← Real.rpow_mul ha]
    congr 1
    ring
  rw [hpow]
  rfl

/-- The actual normalizing integral is positive and finite in ENNReal. -/
theorem brownianEntranceWeight_finitePositive (n : ℕ) {v : ℝ≥0} (hv : v ≠ 0) :
    0 < (∫⁻ y in strictChamber n, ENNReal.ofReal (brownianEntranceWeight n v y)) ∧
      (∫⁻ y in strictChamber n, ENNReal.ofReal (brownianEntranceWeight n v y)) < ∞ := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_brownianEntranceWeight n hv).integrableOn
    (Filter.Eventually.of_forall (brownianEntranceWeight_nonneg n v)),
    integral_brownianEntranceWeight n hv]
  exact ⟨ENNReal.ofReal_pos.mpr (brownianEntranceNormalizer_pos n hv), ENNReal.ofReal_lt_top⟩

/-- Joint measurability in the actual variance and all coordinates. -/
theorem measurable_brownianEntranceDensity (n : ℕ) :
    Measurable (Function.uncurry (brownianEntranceDensity n)) := by
  have hpdf (i : Fin n) : Measurable
      (fun p : ℝ≥0 × (Fin n → ℝ) => gaussianPDFReal 0 p.1 (p.2 i)) :=
    measurable_uncurry_gaussianPDFReal.comp
      (measurable_const.prodMk (measurable_fst.prodMk
        ((measurable_pi_apply i).comp measurable_snd)))
  have hprod : Measurable (fun p : ℝ≥0 × (Fin n → ℝ) =>
      ∏ i, gaussianPDFReal 0 p.1 (p.2 i)) := by
    apply Finset.measurable_prod
    intro i hi
    exact hpdf i
  have hnorm : Measurable (fun p : ℝ≥0 × (Fin n → ℝ) =>
      brownianEntranceNormalizer n p.1) := by
    unfold brownianEntranceNormalizer
    fun_prop
  exact (((continuous_vandermonde.measurable.comp measurable_snd).pow_const 2).mul hprod).div hnorm

/-- Positive Brownian times, used only as a parameter space for probability
measures. No Chapman--Kolmogorov relation is included in this definition. -/
abbrev PositiveBrownianTime := {v : ℝ≥0 // 0 < v}

/-- Actual probability-density kernel in positive time on the strict chamber. -/
def brownianEntranceKernel (n : ℕ) : Kernel PositiveBrownianTime (StrictY n) :=
  densityKernel (chamberVolume n)
    (fun v y => ENNReal.ofReal (brownianEntranceDensity n v.val y.val))

theorem measurable_brownianEntranceKernel_density (n : ℕ) :
    Measurable (Function.uncurry (fun (v : PositiveBrownianTime) (y : StrictY n) =>
      ENNReal.ofReal (brownianEntranceDensity n v.val y.val))) :=
  ((measurable_brownianEntranceDensity n).comp
    ((measurable_subtype_coe.comp measurable_fst).prodMk
      (measurable_subtype_coe.comp measurable_snd))).ennreal_ofReal

theorem brownianEntranceKernel_apply (n : ℕ) (v : PositiveBrownianTime) :
    brownianEntranceKernel n v = (chamberVolume n).withDensity
      (fun y => ENNReal.ofReal (brownianEntranceDensity n v.val y.val)) :=
  densityKernel_apply (chamberVolume n) (measurable_brownianEntranceKernel_density n) v

theorem brownianEntranceKernel_apply_univ (n : ℕ) (v : PositiveBrownianTime) :
    brownianEntranceKernel n v Set.univ = 1 := by
  rw [brownianEntranceKernel_apply, withDensity_apply _ MeasurableSet.univ]
  simp only [Measure.restrict_univ]
  rw [lintegral_chamberVolume n (fun y => ENNReal.ofReal (brownianEntranceDensity n v.val y)),
    ← ofReal_integral_eq_lintegral_ofReal (integrable_brownianEntranceDensity n v.property.ne').integrableOn
      (Filter.Eventually.of_forall (brownianEntranceDensity_nonneg n v.property.ne')),
    integral_brownianEntranceDensity n v.property.ne', ENNReal.ofReal_one]

instance isMarkovKernel_brownianEntranceKernel (n : ℕ) :
    IsMarkovKernel (brownianEntranceKernel n) :=
  ⟨fun v => ⟨brownianEntranceKernel_apply_univ n v⟩⟩

/-- The actual centered Brownian entrance probability measure at a positive time. -/
def brownianEntranceMeasure (n : ℕ) (v : PositiveBrownianTime) : Measure (StrictY n) :=
  brownianEntranceKernel n v

instance isProbabilityMeasure_brownianEntranceMeasure (n : ℕ) (v : PositiveBrownianTime) :
    IsProbabilityMeasure (brownianEntranceMeasure n v) := by
  unfold brownianEntranceMeasure
  infer_instance

end InterlacingDiffusions
