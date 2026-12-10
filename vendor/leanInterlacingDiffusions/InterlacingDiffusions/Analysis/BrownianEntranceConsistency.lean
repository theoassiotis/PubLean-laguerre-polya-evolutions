module

public import InterlacingDiffusions.Analysis.BrownianEntrance
public import InterlacingDiffusions.Kernel.GaussianSemigroup
public import InterlacingDiffusions.Analysis.GaussianConvolution

/-! Measure-level consistency of the corrected centered Brownian entrance
densities, as used in Corollary 2.20 (arXiv:1607.07182v3, printed p19;
saved extract `web-extract-3`, L2214 onwards). No path-process is constructed. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace InterlacingDiffusions

private theorem entrance_bridge_factor (s t : ℝ≥0) (hs : s ≠ 0) (ht : t ≠ 0)
    (y z : ℝ) (k : ℕ) :
    (gaussianPDFReal 0 s y * y ^ k) * gaussianPDFReal y t z =
      gaussianPDFReal 0 (s + t) z *
        (gaussianPDFReal (((s : ℝ) / ((s : ℝ) + t)) * z) (s * t / (s + t)) y * y ^ k) := by
  have h := gaussianPDFReal_mul_factorization 0 y z hs ht
  have hm : ((t : ℝ) * 0 + (s : ℝ) * z) / ((s : ℝ) + t) =
      ((s : ℝ) / ((s : ℝ) + t)) * z := by ring
  rw [hm] at h
  calc
    _ = (gaussianPDFReal 0 s y * gaussianPDFReal y t z) * y ^ k := by ring
    _ = _ := by rw [h]; ring

theorem integrable_gaussian_bridge_monomial {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0)
    (z : ℝ) (k : ℕ) :
    Integrable (fun y : ℝ => (gaussianPDFReal 0 s y * y ^ k) * gaussianPDFReal y t z) volume := by
  have hu : s * t / (s + t) ≠ 0 := by positivity
  simp_rw [entrance_bridge_factor s t hs ht]
  exact (integrable_gaussianPDFReal_mul_pow _ hu k).const_mul _

/-- Actual scalar Gaussian bridge moments, derived from the complete square. -/
theorem integral_gaussian_bridge_monomial {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0)
    (z : ℝ) (k : ℕ) :
    (∫ y : ℝ, (gaussianPDFReal 0 s y * y ^ k) * gaussianPDFReal y t z) =
      gaussianPDFReal 0 (s + t) z *
        ∫ a : ℝ, (((s : ℝ) / ((s : ℝ) + t)) * z + a) ^ k
          ∂gaussianReal 0 (s * t / (s + t)) := by
  have hu : s * t / (s + t) ≠ 0 := by positivity
  simp_rw [entrance_bridge_factor s t hs ht]
  rw [integral_const_mul, integral_gaussianPDFReal_mul_pow _ hu]

private theorem vandermonde_scale {n : ℕ} (c : ℝ) (z : Fin n → ℝ) :
    vandermonde (fun i => c * z i) = (∏ k : Fin n, c ^ k.val) * vandermonde z := by
  have hm : Matrix.vandermonde (fun i => c * z i) =
      Matrix.of (fun i j : Fin n => c ^ j.val * Matrix.vandermonde z i j) := by
    ext i j
    simp [mul_pow]
  unfold vandermonde
  rw [hm, Matrix.det_mul_row]

private theorem entrance_normalizer_scale (n : ℕ) {s t : ℝ≥0} (hs : s ≠ 0) :
    brownianEntranceNormalizer n (s + t) *
      (∏ k : Fin n, ((s : ℝ) / ((s : ℝ) + t)) ^ k.val) =
        brownianEntranceNormalizer n s := by
  have hsum : (s : ℝ) + t ≠ 0 := by positivity
  unfold brownianEntranceNormalizer
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k hk
  simp only [NNReal.coe_add, div_pow]
  field_simp

private theorem det_gaussian_bridge_moments {n : ℕ} (z : Fin n → ℝ)
    {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0) :
    (Matrix.of (fun i j : Fin n =>
      ∫ y : ℝ, (gaussianPDFReal 0 s y * y ^ i.val) * gaussianPDFReal y t (z j))).det =
      (∏ j, gaussianPDFReal 0 (s + t) (z j)) *
        (∏ k : Fin n, ((s : ℝ) / ((s : ℝ) + t)) ^ k.val) * vandermonde z := by
  simp_rw [integral_gaussian_bridge_monomial hs ht]
  have hscale := Matrix.det_mul_row (fun j : Fin n => gaussianPDFReal 0 (s + t) (z j))
    (Matrix.of (fun i j : Fin n =>
      ∫ a : ℝ, (((s : ℝ) / ((s : ℝ) + t)) * z j + a) ^ i.val
        ∂gaussianReal 0 (s * t / (s + t))))
  simp only [Matrix.of_apply] at hscale
  rw [hscale]
  have hdet : (Matrix.of (fun i j : Fin n =>
      ∫ a : ℝ, (((s : ℝ) / ((s : ℝ) + t)) * z j + a) ^ i.val
        ∂gaussianReal 0 (s * t / (s + t)))).det =
      vandermonde (fun j => ((s : ℝ) / ((s : ℝ) + t)) * z j) := by
    rw [← Matrix.det_transpose]
    exact det_integral_shift_powers (gaussianReal 0 (s * t / (s + t))) _
      (fun k _ => integrable_pow_gaussianReal _ _ k)
  rw [hdet, vandermonde_scale, mul_assoc]

private theorem entrance_core_det_form {n : ℕ} (s t : ℝ≥0) (z y : Fin n → ℝ) :
    (Matrix.of (fun i j : Fin n => gaussianPDFReal 0 s (y j) * (y j) ^ i.val)).det *
      (Matrix.of (fun i j : Fin n => gaussianPDFReal (y j) t (z i))).det =
      vandermonde y * (∏ i, gaussianPDFReal 0 s (y i)) *
        determinantKernel (fun a b => gaussianPDFReal a t b) y z := by
  have hf := Matrix.det_mul_row (fun j : Fin n => gaussianPDFReal 0 s (y j))
    (Matrix.of (fun i j : Fin n => y j ^ i.val))
  simp only [Matrix.of_apply] at hf
  have hmono : (Matrix.of (fun i j : Fin n => y j ^ i.val)).det = vandermonde y := by
    rw [← Matrix.det_transpose]
    rfl
  have hg : (Matrix.of (fun i j : Fin n => gaussianPDFReal (y j) t (z i))).det =
      determinantKernel (fun a b => gaussianPDFReal a t b) y z := by
    rw [← Matrix.det_transpose]
    rfl
  rw [hf, hmono, hg]
  ring

theorem integrableOn_brownian_entrance_core {n : ℕ} (z : Fin n → ℝ)
    {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0) :
    IntegrableOn (fun y : Fin n → ℝ =>
      vandermonde y * (∏ i, gaussianPDFReal 0 s (y i)) *
        determinantKernel (fun a b => gaussianPDFReal a t b) y z)
      (strictChamber n) volume := by
  have h := integrableOn_ordered_andreief volume
    (fun i : Fin n => fun y => gaussianPDFReal 0 s y * y ^ i.val)
    (fun j : Fin n => fun y => gaussianPDFReal y t (z j))
    (fun i j => integrable_gaussian_bridge_monomial hs ht (z j) i.val)
  simpa only [entrance_core_det_form, volume_pi] using h

/-- Ordered determinant integration of the actual Gaussian bridge moments. -/
theorem integral_brownian_entrance_core {n : ℕ} (z : Fin n → ℝ)
    {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0) :
    (∫ y : Fin n → ℝ in strictChamber n,
      vandermonde y * (∏ i, gaussianPDFReal 0 s (y i)) *
        determinantKernel (fun a b => gaussianPDFReal a t b) y z) =
      (∏ j, gaussianPDFReal 0 (s + t) (z j)) *
        (∏ k : Fin n, ((s : ℝ) / ((s : ℝ) + t)) ^ k.val) * vandermonde z := by
  have h := integral_ordered_andreief volume
    (fun i : Fin n => fun y => gaussianPDFReal 0 s y * y ^ i.val)
    (fun j : Fin n => fun y => gaussianPDFReal y t (z j))
    (fun i j => integrable_gaussian_bridge_monomial hs ht (z j) i.val)
  rw [det_gaussian_bridge_moments z hs ht] at h
  simpa only [entrance_core_det_form, volume_pi] using h

private theorem entrance_convolution_cancel {n : ℕ} (s t : ℝ≥0) (z y : Fin n → ℝ)
    (hy : y ∈ strictChamber n) :
    brownianEntranceDensity n s y * determinantKernel (fun a b => gaussianPDFReal a t b) y z *
        vandermonde z / vandermonde y =
      (vandermonde z / brownianEntranceNormalizer n s) *
        (vandermonde y * (∏ i, gaussianPDFReal 0 s (y i)) *
          determinantKernel (fun a b => gaussianPDFReal a t b) y z) := by
  have hV : vandermonde y ≠ 0 := (vandermonde_pos hy).ne'
  unfold brownianEntranceDensity brownianEntranceWeight
  field_simp

theorem integrableOn_brownianEntranceDensity_comp {n : ℕ} (z : Fin n → ℝ)
    {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0) :
    IntegrableOn (fun y : Fin n → ℝ =>
      brownianEntranceDensity n s y * determinantKernel (fun a b => gaussianPDFReal a t b) y z *
        vandermonde z / vandermonde y) (strictChamber n) volume := by
  apply ((integrableOn_brownian_entrance_core z hs ht).const_mul
    (vandermonde z / brownianEntranceNormalizer n s)).congr
  filter_upwards [ae_restrict_mem (measurableSet_strictChamber n)] with y hy
  exact (entrance_convolution_cancel s t z y hy).symm

/-- Actual real-density consistency on the strict chamber. -/
theorem integral_brownianEntranceDensity_comp {n : ℕ} (z : Fin n → ℝ)
    {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0) :
    (∫ y : Fin n → ℝ in strictChamber n,
      brownianEntranceDensity n s y * determinantKernel (fun a b => gaussianPDFReal a t b) y z *
        vandermonde z / vandermonde y) = brownianEntranceDensity n (s + t) z := by
  have hsum : s + t ≠ 0 := by positivity
  have hD := entrance_normalizer_scale n (t := t) hs
  have hDsum : brownianEntranceNormalizer n (s + t) ≠ 0 :=
    (brownianEntranceNormalizer_pos n hsum).ne'
  have hscale : (∏ k : Fin n, ((s : ℝ) / ((s : ℝ) + t)) ^ k.val) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro k hk
    positivity
  rw [integral_congr_ae (show
    (fun y : Fin n → ℝ => brownianEntranceDensity n s y *
      determinantKernel (fun a b => gaussianPDFReal a t b) y z * vandermonde z / vandermonde y) =ᵐ[
        volume.restrict (strictChamber n)]
    (fun y => (vandermonde z / brownianEntranceNormalizer n s) *
      (vandermonde y * (∏ i, gaussianPDFReal 0 s (y i)) *
        determinantKernel (fun a b => gaussianPDFReal a t b) y z)) by
      filter_upwards [ae_restrict_mem (measurableSet_strictChamber n)] with y hy
      exact entrance_convolution_cancel s t z y hy),
    integral_const_mul, integral_brownian_entrance_core z hs ht]
  unfold brownianEntranceDensity brownianEntranceWeight
  rw [← hD]
  field_simp

private theorem measurable_dyson_density (n : ℕ) (t : ℝ≥0) :
    Measurable (Function.uncurry (fun y z : StrictY n =>
      ENNReal.ofReal (determinantKernel (fun a b => gaussianPDFReal a t b) y.val z.val) *
        (chamberVandermonde n z / chamberVandermonde n y))) := by
  have hw := measurable_weight (measurable_chamberVandermonde n)
    (measurable_chamberVandermonde n) 1
  simp only [one_mul] at hw
  exact (measurable_gaussianKMPositive_density n t).mul hw

/-- The actual positive-time Dyson kernel has the expected density, with its
Vandermonde ratio relative to chamber Lebesgue measure. -/
theorem gaussianDyson_eq_densityKernel (n : ℕ) {t : ℝ≥0} (ht : t ≠ 0) :
    gaussianDyson n t = densityKernel (chamberVolume n) (fun y z : StrictY n =>
      ENNReal.ofReal (determinantKernel (fun a b => gaussianPDFReal a t b) y.val z.val) *
        (chamberVandermonde n z / chamberVandermonde n y)) := by
  apply Kernel.ext_fun
  intro y h hh
  rw [gaussianDyson_of_ne_zero n ht]
  unfold gaussianDysonPositive hTransform
  rw [lintegral_weightedKernel _ _ (measurable_chamberVandermonde n)
    (measurable_chamberVandermonde n) y hh]
  simp only [inv_one, one_mul]
  have htest : Measurable (fun z : StrictY n =>
      (chamberVandermonde n z / chamberVandermonde n y) * h z) :=
    ((measurable_chamberVandermonde n).div_const _).mul hh
  change (∫⁻ z, (chamberVandermonde n z / chamberVandermonde n y) * h z
    ∂densityKernel (chamberVolume n)
      (fun y z : StrictY n => ENNReal.ofReal
        (determinantKernel (fun a b => gaussianPDFReal a t b) y.val z.val)) y) = _
  rw [lintegral_densityKernel _ (measurable_gaussianKMPositive_density n t) y htest,
    lintegral_densityKernel _ (measurable_dyson_density n t) y hh]
  simp only [mul_assoc]

/-- Actual ENNReal convolution of entrance and Dyson densities. -/
theorem lintegral_brownianEntranceDensity_comp (n : ℕ) (s : PositiveBrownianTime)
    {t : ℝ≥0} (ht : t ≠ 0) (z : StrictY n) :
    (∫⁻ y : StrictY n,
      ENNReal.ofReal (brownianEntranceDensity n s.val y.val) *
        (ENNReal.ofReal (determinantKernel (fun a b => gaussianPDFReal a t b) y.val z.val) *
          (chamberVandermonde n z / chamberVandermonde n y)) ∂chamberVolume n) =
      ENNReal.ofReal (brownianEntranceDensity n (s.val + t) z.val) := by
  have hint := integrable_chamberVolume
    (integrableOn_brownianEntranceDensity_comp z.val s.property.ne' ht)
  have hpoint (y : StrictY n) :
      ENNReal.ofReal (brownianEntranceDensity n s.val y.val) *
        (ENNReal.ofReal (determinantKernel (fun a b => gaussianPDFReal a t b) y.val z.val) *
          (chamberVandermonde n z / chamberVandermonde n y)) =
        ENNReal.ofReal (brownianEntranceDensity n s.val y.val *
          determinantKernel (fun a b => gaussianPDFReal a t b) y.val z.val *
            vandermonde z.val / vandermonde y.val) := by
    have hdet := gaussian_determinant_nonneg y.val z.val t y.property.monotone z.property.monotone
    have hrho := brownianEntranceDensity_nonneg n s.property.ne' y.val
    rw [ENNReal.ofReal_div_of_pos (vandermonde_pos y.property),
      ENNReal.ofReal_mul (mul_nonneg hrho hdet), ENNReal.ofReal_mul hrho]
    unfold chamberVandermonde
    simp only [div_eq_mul_inv]
    ac_rfl
  simp_rw [hpoint]
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · congr 1
    rw [integral_chamberVolume n (fun y => brownianEntranceDensity n s.val y *
      determinantKernel (fun a b => gaussianPDFReal a t b) y z.val *
        vandermonde z.val / vandermonde y),
      integral_brownianEntranceDensity_comp z.val s.property.ne' ht]
  · apply Filter.Eventually.of_forall
    intro y
    exact div_nonneg
      (mul_nonneg (mul_nonneg (brownianEntranceDensity_nonneg n s.property.ne' y.val)
        (gaussian_determinant_nonneg _ _ t y.property.monotone z.property.monotone))
        (vandermonde_pos z.property).le) (vandermonde_pos y.property).le

/-- Adding a nonnegative elapsed time to a positive entrance time. -/
def positiveBrownianTimeAdd (t : ℝ≥0) (s : PositiveBrownianTime) : PositiveBrownianTime :=
  ⟨s.val + t, add_pos_of_pos_of_nonneg s.property (by positivity)⟩

theorem measurable_positiveBrownianTimeAdd (t : ℝ≥0) : Measurable (positiveBrownianTimeAdd t) := by
  unfold positiveBrownianTimeAdd
  fun_prop

/-- The corrected centered Brownian entrance probability measures are
consistent with the actual analytic Dyson semigroup at every nonnegative
elapsed time. This statement constructs no path-space process. -/
theorem brownianEntranceKernel_consistency (n : ℕ) (t : ℝ≥0) :
    gaussianDyson n t ∘ₖ brownianEntranceKernel n =
      (brownianEntranceKernel n).comap (positiveBrownianTimeAdd t)
        (measurable_positiveBrownianTimeAdd t) := by
  by_cases ht : t = 0
  · subst t
    ext s u hu
    simp [positiveBrownianTimeAdd]
  rw [gaussianDyson_eq_densityKernel n ht]
  change densityKernel (chamberVolume n) _ ∘ₖ densityKernel (chamberVolume n) _ = _
  rw [densityKernel_comp (chamberVolume n) (chamberVolume n)
    (measurable_brownianEntranceKernel_density n) (measurable_dyson_density n t)]
  apply Kernel.ext
  intro s
  rw [densityKernel_apply (chamberVolume n)
    (measurable_density_convolution (chamberVolume n)
      (measurable_brownianEntranceKernel_density n) (measurable_dyson_density n t)) s,
    Kernel.comap_apply, brownianEntranceKernel_apply]
  congr 1
  funext z
  exact lintegral_brownianEntranceDensity_comp n s ht z

/-- The same consistency statement for the actual positive-time probability
measures, using Mathlib's measure--kernel composition `Measure.bind`. -/
theorem brownianEntranceMeasure_consistency (n : ℕ) (s : PositiveBrownianTime) (t : ℝ≥0) :
    (brownianEntranceMeasure n s).bind (gaussianDyson n t) =
      brownianEntranceMeasure n (positiveBrownianTimeAdd t s) := by
  have h := congrArg (fun κ : Kernel PositiveBrownianTime (StrictY n) => κ s)
    (brownianEntranceKernel_consistency n t)
  simpa only [Kernel.comp_apply, Kernel.comap_apply, brownianEntranceMeasure] using h

end InterlacingDiffusions
