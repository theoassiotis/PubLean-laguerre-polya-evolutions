module

public import InterlacingDiffusions.Analysis.BrownianEntranceConsistency
public import Mathlib.Probability.Kernel.Composition.MapComap

/-! Translation of the actual Brownian entrance probability densities and
analytic Dyson kernels. No colliding-start path process is constructed. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace InterlacingDiffusions

/-- Translation by a common scalar on the actual strict-chamber subtype. -/
def chamberShift (n : ℕ) (c : ℝ) : StrictY n ≃ᵐ StrictY n where
  toFun y := ⟨fun i => c + y.val i, y.property.const_add c⟩
  invFun y := ⟨fun i => -c + y.val i, y.property.const_add (-c)⟩
  left_inv y := by ext i; simp
  right_inv y := by ext i; simp
  measurable_toFun := by
    apply Measurable.subtype_mk
    exact measurable_pi_iff.mpr (fun i => measurable_const.add
      ((measurable_pi_apply i).comp measurable_subtype_coe))
  measurable_invFun := by
    apply Measurable.subtype_mk
    exact measurable_pi_iff.mpr (fun i => measurable_const.add
      ((measurable_pi_apply i).comp measurable_subtype_coe))

@[simp] theorem chamberShift_apply (n : ℕ) (c : ℝ) (y : StrictY n) (i : Fin n) :
    (chamberShift n c y).val i = c + y.val i := rfl

theorem vandermonde_translation {n : ℕ} (c : ℝ) (y : Fin n → ℝ) :
    vandermonde (fun i => c + y i) = vandermonde y := by
  unfold vandermonde
  simpa only [add_comm c] using Matrix.det_vandermonde_add y c

private def ambientShift (n : ℕ) (c : ℝ) : (Fin n → ℝ) → (Fin n → ℝ) :=
  fun y i => c + y i

private theorem measurePreserving_ambientShift (n : ℕ) (c : ℝ) :
    MeasurePreserving (ambientShift n c) volume volume :=
  measurePreserving_add_left volume (fun _ : Fin n => c)

/-- Common translation preserves ordinary chamber Lebesgue measure. -/
theorem measurePreserving_chamberShift (n : ℕ) (c : ℝ) :
    MeasurePreserving (chamberShift n c) (chamberVolume n) (chamberVolume n) := by
  refine ⟨(chamberShift n c).measurable, ?_⟩
  apply (strictYEmbedding n).map_injective
  rw [Measure.map_map (measurable_subtype_coe) (chamberShift n c).measurable]
  change ((chamberVolume n).map (ambientShift n c ∘ Subtype.val)) = _
  have hm : Measurable (ambientShift n c) := by
    unfold ambientShift
    fun_prop
  rw [← Measure.map_map hm measurable_subtype_coe, chamberVolume_map]
  have hpre : ambientShift n c ⁻¹' strictChamber n = strictChamber n := by
    ext y
    change StrictMono (fun i => c + y i) ↔ StrictMono y
    simp only [StrictMono, add_lt_add_iff_left]
  rw [← hpre, ← Measure.restrict_map hm
    (measurableSet_strictChamber n), (measurePreserving_ambientShift n c).map_eq]
  rw [hpre]

theorem gaussianPDFReal_common_translation (c a b : ℝ) (v : ℝ≥0) :
    gaussianPDFReal (c + a) v (c + b) = gaussianPDFReal a v b := by
  unfold gaussianPDFReal
  congr 2
  ring

/-- The literal corrected density for a common coalesced starting point `c`. -/
def translatedBrownianEntranceDensity (n : ℕ) (c : ℝ) (v : ℝ≥0) (y : Fin n → ℝ) : ℝ :=
  vandermonde y ^ 2 * (∏ i, gaussianPDFReal c v (y i)) / brownianEntranceNormalizer n v

theorem translatedBrownianEntranceDensity_shift (n : ℕ) (c : ℝ) (v : ℝ≥0) (y : Fin n → ℝ) :
    translatedBrownianEntranceDensity n c v (fun i => c + y i) = brownianEntranceDensity n v y := by
  have hpdf (i : Fin n) : gaussianPDFReal c v (c + y i) = gaussianPDFReal 0 v (y i) := by
    simpa only [add_zero] using gaussianPDFReal_common_translation c 0 (y i) v
  unfold translatedBrownianEntranceDensity brownianEntranceDensity brownianEntranceWeight
  rw [vandermonde_translation]
  simp_rw [hpdf]

theorem translatedBrownianEntranceDensity_eq_centered (n : ℕ) (c : ℝ) (v : ℝ≥0) (y : Fin n → ℝ) :
    translatedBrownianEntranceDensity n c v y =
      brownianEntranceDensity n v (fun i => -c + y i) := by
  simpa only [← add_assoc, add_neg_cancel, zero_add] using
    translatedBrownianEntranceDensity_shift n c v (fun i => -c + y i)

private theorem map_withDensity_chamberShift (n : ℕ) (c : ℝ) (f : StrictY n → ℝ≥0∞)
    (hf : Measurable f) :
    ((chamberVolume n).withDensity f).map (chamberShift n c) =
      (chamberVolume n).withDensity (fun y => f ((chamberShift n c).symm y)) := by
  ext S hS
  rw [Measure.map_apply (chamberShift n c).measurable hS,
    withDensity_apply _ ((chamberShift n c).measurable hS), withDensity_apply _ hS]
  have h := (measurePreserving_chamberShift n c).setLIntegral_comp_preimage hS
    (hf.comp (chamberShift n c).symm.measurable)
  simpa only [Function.comp_apply, MeasurableEquiv.symm_apply_apply] using h

/-- The actual entrance measure translated from zero to the coalesced point `c`. -/
def translatedBrownianEntranceMeasure (n : ℕ) (c : ℝ) (s : PositiveBrownianTime) : Measure (StrictY n) :=
  (brownianEntranceMeasure n s).map (chamberShift n c)

/-- Exact density relative to ordinary chamber Lebesgue measure, not merely
a formal relabelling of the centered probability measure. -/
theorem translatedBrownianEntranceMeasure_eq_density (n : ℕ) (c : ℝ) (s : PositiveBrownianTime) :
    translatedBrownianEntranceMeasure n c s = (chamberVolume n).withDensity
      (fun y => ENNReal.ofReal (translatedBrownianEntranceDensity n c s.val y.val)) := by
  unfold translatedBrownianEntranceMeasure brownianEntranceMeasure
  rw [brownianEntranceKernel_apply]
  have hf : Measurable (fun y : StrictY n => ENNReal.ofReal (brownianEntranceDensity n s.val y.val)) :=
    (measurable_brownianEntranceKernel_density n).of_uncurry_left
  rw [map_withDensity_chamberShift n c _ hf]
  congr 1
  funext y
  rw [translatedBrownianEntranceDensity_eq_centered]
  rfl

instance isProbabilityMeasure_translatedBrownianEntranceMeasure (n : ℕ) (c : ℝ) (s : PositiveBrownianTime) :
    IsProbabilityMeasure (translatedBrownianEntranceMeasure n c s) := by
  constructor
  rw [translatedBrownianEntranceMeasure, Measure.map_apply (chamberShift n c).measurable MeasurableSet.univ]
  simp

theorem translatedBrownianEntranceDensity_nonneg (n : ℕ) (c : ℝ) (s : PositiveBrownianTime)
    (y : Fin n → ℝ) : 0 ≤ translatedBrownianEntranceDensity n c s.val y := by
  rw [translatedBrownianEntranceDensity_eq_centered]
  exact brownianEntranceDensity_nonneg n s.property.ne' _

theorem integral_translatedBrownianEntranceDensity (n : ℕ) (c : ℝ) (s : PositiveBrownianTime) :
    (∫⁻ y : StrictY n, ENNReal.ofReal (translatedBrownianEntranceDensity n c s.val y.val)
      ∂chamberVolume n) = 1 := by
  have h : translatedBrownianEntranceMeasure n c s Set.univ = 1 := measure_univ
  rw [translatedBrownianEntranceMeasure_eq_density, withDensity_apply _ MeasurableSet.univ] at h
  simpa only [Measure.restrict_univ] using h

theorem integrable_translatedBrownianEntranceDensity (n : ℕ) (c : ℝ) (s : PositiveBrownianTime) :
    Integrable (translatedBrownianEntranceDensity n c s.val) volume := by
  have h := (measurePreserving_ambientShift n (-c)).integrable_comp_of_integrable
    (integrable_brownianEntranceDensity n s.property.ne')
  change Integrable (fun y : Fin n → ℝ =>
    brownianEntranceDensity n s.val (fun i => -c + y i)) volume at h
  simpa only [← translatedBrownianEntranceDensity_eq_centered] using h

/-- The literal translated Lebesgue density has chamber mass one. -/
theorem integral_translatedBrownianEntranceDensity_real (n : ℕ) (c : ℝ) (s : PositiveBrownianTime) :
    (∫ y : Fin n → ℝ in strictChamber n, translatedBrownianEntranceDensity n c s.val y) = 1 := by
  have h := integral_translatedBrownianEntranceDensity n c s
  rw [lintegral_chamberVolume n
    (fun y => ENNReal.ofReal (translatedBrownianEntranceDensity n c s.val y)),
    ← ofReal_integral_eq_lintegral_ofReal
      (integrable_translatedBrownianEntranceDensity n c s).integrableOn
      (Filter.Eventually.of_forall (translatedBrownianEntranceDensity_nonneg n c s))] at h
  exact ENNReal.ofReal_eq_one.mp h

private theorem gaussian_determinant_translation {n : ℕ} (c : ℝ) (v : ℝ≥0) (x y : StrictY n) :
    determinantKernel (fun a b => gaussianPDFReal a v b)
        (chamberShift n c x).val (chamberShift n c y).val =
      determinantKernel (fun a b => gaussianPDFReal a v b) x.val y.val := by
  unfold determinantKernel
  congr 1
  ext i j
  exact gaussianPDFReal_common_translation c (x.val i) (y.val j) v

private theorem chamberVandermonde_shift (n : ℕ) (c : ℝ) (y : StrictY n) :
    chamberVandermonde n (chamberShift n c y) = chamberVandermonde n y := by
  unfold chamberVandermonde
  change ENNReal.ofReal (vandermonde (fun i => c + y.val i)) = _
  rw [vandermonde_translation]

private def dysonDensity (n : ℕ) (v : ℝ≥0) (x y : StrictY n) : ℝ≥0∞ :=
  ENNReal.ofReal (determinantKernel (fun a b => gaussianPDFReal a v b) x.val y.val) *
    (chamberVandermonde n y / chamberVandermonde n x)

private theorem measurable_dysonDensity (n : ℕ) (v : ℝ≥0) :
    Measurable (Function.uncurry (dysonDensity n v)) := by
  have hw := measurable_weight (measurable_chamberVandermonde n)
    (measurable_chamberVandermonde n) 1
  simp only [one_mul] at hw
  exact (measurable_gaussianKMPositive_density n v).mul hw

private theorem dysonDensity_shift (n : ℕ) (c : ℝ) (v : ℝ≥0) (x y : StrictY n) :
    dysonDensity n v (chamberShift n c x) (chamberShift n c y) = dysonDensity n v x y := by
  unfold dysonDensity
  rw [gaussian_determinant_translation, chamberVandermonde_shift, chamberVandermonde_shift]

/-- Actual translation covariance of the analytic Dyson transition measures. -/
theorem gaussianDyson_translation (n : ℕ) (c : ℝ) (t : ℝ≥0) (x : StrictY n) :
    (gaussianDyson n t x).map (chamberShift n c) = gaussianDyson n t (chamberShift n c x) := by
  by_cases ht : t = 0
  · subst t
    simp [Kernel.id_apply]
  rw [gaussianDyson_eq_densityKernel n ht]
  change ((densityKernel (chamberVolume n) (dysonDensity n t)) x).map (chamberShift n c) =
    densityKernel (chamberVolume n) (dysonDensity n t) (chamberShift n c x)
  rw [densityKernel_apply _ (measurable_dysonDensity n t),
    densityKernel_apply _ (measurable_dysonDensity n t),
    map_withDensity_chamberShift n c _ (measurable_dysonDensity n t).of_uncurry_left]
  congr 1
  funext z
  have h := dysonDensity_shift n c t x ((chamberShift n c).symm z)
  simpa only [MeasurableEquiv.apply_symm_apply] using h.symm

/-- The corrected entrance measures from any common real point satisfy actual
measure--kernel consistency with the analytic Dyson semigroup. -/
theorem translatedBrownianEntranceMeasure_consistency (n : ℕ) (c : ℝ)
    (s : PositiveBrownianTime) (t : ℝ≥0) :
    (translatedBrownianEntranceMeasure n c s).bind (gaussianDyson n t) =
      translatedBrownianEntranceMeasure n c (positiveBrownianTimeAdd t s) := by
  unfold translatedBrownianEntranceMeasure
  rw [Measure.bind_map (chamberShift n c).measurable.aemeasurable
    (gaussianDyson n t).measurable.aemeasurable]
  have hfun : (fun x : StrictY n => gaussianDyson n t (chamberShift n c x)) =
      (fun x => (gaussianDyson n t x).map (chamberShift n c)) := by
    funext x
    exact (gaussianDyson_translation n c t x).symm
  rw [hfun, ← Measure.map_bind (gaussianDyson n t).measurable.aemeasurable
    (chamberShift n c).measurable.aemeasurable,
    brownianEntranceMeasure_consistency]

end InterlacingDiffusions
