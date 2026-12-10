import ISDE.Dynamics
import ISDE.Probability.GoodHittingLevels
import ISDE.Probability.PolishPath
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! Stopped-prefix tests for the martingale identities after (130) of
arXiv:2408.00717v2, §4.2. -/

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal Topology

namespace ISDE

section StoppedPast

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  [MetrizableSpace E] [SecondCountableTopology E]

/-- Stopping at a deterministic time gives a path measurable for the
natural filtration at that time. -/
theorem measurable_stopPathAtTime_pathFiltration (s : Time) :
    Measurable[pathFiltration s, inferInstance] (fun p : Path E => stopPathAtTime p s) := by
  have hX : StronglyAdapted (pathFiltration (E := E)) (fun r (p : Path E) => p r) :=
    Filtration.stronglyAdapted_natural (fun r => (ContinuousMap.measurable_eval r).stronglyMeasurable)
  apply (@ContinuousMap.measurable_iff_eval Time E _ _ _ _ _ _ _ _ (Path E) (pathFiltration s) _).mpr
  intro r
  change Measurable[pathFiltration s, inferInstance] (fun p : Path E => p (min r s))
  exact ((hX (min r s)).mono (pathFiltration.mono (min_le_right _ _))).measurable

/-- The past σ-algebra is precisely the pullback of the Borel σ-algebra
of the compact-open path space along the stopped-prefix map. -/
theorem pathFiltration_eq_comap_stopPathAtTime (s : Time) :
    pathFiltration (E := E) s = MeasurableSpace.comap (fun p : Path E => stopPathAtTime p s) inferInstance := by
  let S (p : Path E) := stopPathAtTime p s
  let φ (p : Path E) (r : Iic s) := p r.val
  have hs : Measurable[MeasurableSpace.comap S inferInstance, inferInstance] S := comap_measurable S
  have hφ : Measurable[MeasurableSpace.comap S inferInstance, inferInstance] φ := by
    apply (@measurable_pi_iff (Path E) (Iic s) (fun _ => E) (MeasurableSpace.comap S inferInstance) _ φ).mpr
    intro r
    have hr : (r : Time) ≤ s := r.property
    simpa only [S, φ, Function.comp_def, stopPathAtTime_apply, min_eq_left hr] using
      (ContinuousMap.measurable_eval r.val).comp hs
  refine le_antisymm ?_ (measurable_stopPathAtTime_pathFiltration (E := E) s).comap_le
  have he : pathFiltration (E := E) s = MeasurableSpace.comap φ inferInstance :=
    Filtration.natural_eq_comap _ _ s
  rw [he]
  exact hφ.comap_le

private theorem measurable_stopPathAtTime (s : Time) :
    Measurable (fun p : Path E => stopPathAtTime p s) :=
  (measurable_stopPathAtTime_pathFiltration (E := E) s).mono (pathFiltration.le s) le_rfl

omit [MeasurableSpace E] [BorelSpace E] [MetrizableSpace E] [SecondCountableTopology E] in
private theorem stopPathAtTime_idempotent (s : Time) (p : Path E) :
    stopPathAtTime (stopPathAtTime p s) s = stopPathAtTime p s := by
  ext r
  simp only [stopPathAtTime_apply, min_assoc, min_self]

end StoppedPast

section SignedDensities

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  {μ : Measure Ω} {φ : Ω → Y} (hφ : Measurable φ)

include hφ

private theorem integral_map_withDensity_ofReal {f : Ω → ℝ} (hf : AEMeasurable f μ)
    {H : Y → ℝ} (hH : Measurable H) :
    (∫ y, H y ∂(μ.withDensity fun p => ENNReal.ofReal (f p)).map φ) =
      ∫ p, H (φ p) * max (f p) 0 ∂μ := by
  rw [integral_map hφ.aemeasurable hH.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hf.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _]
  exact integral_congr_ae (Eventually.of_forall fun p => by
    simp only [ENNReal.toReal_ofReal', smul_eq_mul, mul_comm])

private theorem integral_mul_eq_sub_map_withDensity {f : Ω → ℝ} (hf : Integrable f μ)
    {H : Y → ℝ} (hH : Measurable H) {C : ℝ} (hC : ∀ y, ‖H y‖ ≤ C) :
    (∫ p, H (φ p) * f p ∂μ) =
      (∫ y, H y ∂(μ.withDensity fun p => ENNReal.ofReal (f p)).map φ) -
        ∫ y, H y ∂(μ.withDensity fun p => ENNReal.ofReal (-f p)).map φ := by
  have hfn : AEMeasurable (fun p => -f p) μ := hf.neg.aemeasurable
  rw [integral_map_withDensity_ofReal hφ hf.aemeasurable hH,
    integral_map_withDensity_ofReal hφ hfn hH]
  have hpos : Integrable (fun p => max (f p) 0) μ := hf.sup (integrable_zero Ω ℝ μ)
  have hneg : Integrable (fun p => max (-f p) 0) μ := hf.neg.sup (integrable_zero Ω ℝ μ)
  have hHφ : AEStronglyMeasurable (fun p => H (φ p)) μ := (hH.comp hφ).aestronglyMeasurable
  have hCφ : ∀ᵐ p ∂μ, ‖H (φ p)‖ ≤ C := Eventually.of_forall fun p => hC (φ p)
  rw [← integral_sub (hpos.bdd_mul hHφ hCφ) (hneg.bdd_mul hHφ hCφ)]
  apply integral_congr_ae
  exact Eventually.of_forall fun p => by
    change H (φ p) * f p = H (φ p) * max (f p) 0 - H (φ p) * max (-f p) 0
    rw [← mul_sub]
    by_cases h : 0 ≤ f p
    · simp only [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · simp only [max_eq_right (le_of_not_ge h), max_eq_left (neg_nonneg.mpr (le_of_not_ge h)), zero_sub, neg_neg]

private theorem setIntegral_zero_iff_map_signedDensities_eq {f : Ω → ℝ} (hf : Integrable f μ) :
    (∀ B : Set Y, MeasurableSet B → (∫ p in φ ⁻¹' B, f p ∂μ) = 0) ↔
      (μ.withDensity fun p => ENNReal.ofReal (f p)).map φ =
        (μ.withDensity fun p => ENNReal.ofReal (-f p)).map φ := by
  let U := μ.withDensity fun p => ENNReal.ofReal (f p)
  let V := μ.withDensity fun p => ENNReal.ofReal (-f p)
  let : IsFiniteMeasure U := isFiniteMeasure_withDensity_ofReal hf.2
  let : IsFiniteMeasure V := isFiniteMeasure_withDensity_ofReal hf.neg.2
  have hI (B : Set Y) (hB : MeasurableSet B) :
      (∫ p in φ ⁻¹' B, f p ∂μ) = (U.map φ).real B - (V.map φ).real B := by
    let H := B.indicator (fun _ : Y => (1 : ℝ))
    have hH : Measurable H := measurable_const.indicator hB
    have hC (y : Y) : ‖H y‖ ≤ 1 := by
      by_cases hy : y ∈ B <;> simp [H, hy]
    have hA : (fun p => H (φ p) * f p) = (φ ⁻¹' B).indicator f := by
      funext p
      by_cases hp : φ p ∈ B <;> simp [H, hp]
    have he := integral_mul_eq_sub_map_withDensity hφ hf hH hC
    rw [hA, integral_indicator (hφ hB)] at he
    simpa only [H, U, V, integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one] using he
  change (∀ B : Set Y, MeasurableSet B → _) ↔ U.map φ = V.map φ
  constructor
  · intro h
    ext B hB
    have he := (hI B hB).symm.trans (h B hB)
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (sub_eq_zero.mp he)
  · intro h B hB
    rw [hI B hB, h, sub_self]

end SignedDensities

section TestFunctions

variable {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure (Path E)} {F G : Path E → ℝ}

/-- Bounded continuous multipliers of the stopped prefix determine
the restricted integrals on every past event. -/
theorem setIntegral_eq_on_pathFiltration_of_boundedContinuous_tests (s : Time)
    (hF : Integrable F μ) (hG : Integrable G μ)
    (hTests : ∀ H : Path E →ᵇ ℝ,
      (∫ p, H (stopPathAtTime p s) * F p ∂μ) = ∫ p, H (stopPathAtTime p s) * G p ∂μ)
    (A : Set (Path E)) (hA : MeasurableSet[pathFiltration s] A) :
    (∫ p in A, F p ∂μ) = ∫ p in A, G p ∂μ := by
  let : PolishSpace (Path E) := polishSpace_path E
  let S (p : Path E) := stopPathAtTime p s
  let f := F - G
  have hf : Integrable f μ := hF.sub hG
  let U := μ.withDensity fun p => ENNReal.ofReal (f p)
  let V := μ.withDensity fun p => ENNReal.ofReal (-f p)
  let : IsFiniteMeasure U := isFiniteMeasure_withDensity_ofReal hf.2
  let : IsFiniteMeasure V := isFiniteMeasure_withDensity_ofReal hf.neg.2
  have hS : Measurable S := measurable_stopPathAtTime s
  have hUV : U.map S = V.map S := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro H
    have hH : Measurable (H : Path E → ℝ) := H.continuous.measurable
    have he := integral_mul_eq_sub_map_withDensity hS hf hH H.norm_coe_le_norm
    change (∫ p, H (S p) * (F p - G p) ∂μ) = (∫ y, H y ∂U.map S) - ∫ y, H y ∂V.map S at he
    simp only [mul_sub] at he
    have hm : AEStronglyMeasurable (fun p => H (S p)) μ := (hH.comp hS).aestronglyMeasurable
    have hb : ∀ᵐ p ∂μ, ‖H (S p)‖ ≤ ‖H‖ := Eventually.of_forall fun p => H.norm_coe_le_norm _
    rw [integral_sub (hF.bdd_mul hm hb) (hG.bdd_mul hm hb), hTests H, sub_self] at he
    exact sub_eq_zero.mp he.symm
  rw [pathFiltration_eq_comap_stopPathAtTime] at hA
  obtain ⟨B,hB,rfl⟩ := hA
  have he := (setIntegral_zero_iff_map_signedDensities_eq hS hf).mpr hUV B hB
  change (∫ p in S ⁻¹' B, F p - G p ∂μ) = 0 at he
  rw [integral_sub hF.integrableOn hG.integrableOn] at he
  exact sub_eq_zero.mp he

/-- Eventwise equality of the restricted integrals implies equality
against any bounded measurable multiplier from the same past. -/
theorem integral_mul_eq_of_setIntegral_eq_on_pathFiltration (s : Time)
    (hF : Integrable F μ) (hG : Integrable G μ)
    (hEvents : ∀ A : Set (Path E), MeasurableSet[pathFiltration s] A →
      (∫ p in A, F p ∂μ) = ∫ p in A, G p ∂μ)
    (H : Path E → ℝ) (hH : Measurable[pathFiltration s, inferInstance] H)
    {C : ℝ} (hBound : ∀ p, ‖H p‖ ≤ C) :
    (∫ p, H p * F p ∂μ) = ∫ p, H p * G p ∂μ := by
  let S (p : Path E) := stopPathAtTime p s
  let f := F - G
  have hf : Integrable f μ := hF.sub hG
  have hS : Measurable S := measurable_stopPathAtTime s
  have hMap := (setIntegral_zero_iff_map_signedDensities_eq hS hf).mp (by
    intro B hB
    have hA : MeasurableSet[pathFiltration s] (S ⁻¹' B) :=
      measurable_stopPathAtTime_pathFiltration s hB
    change (∫ p in S ⁻¹' B, F p - G p ∂μ) = 0
    rw [integral_sub hF.integrableOn hG.integrableOn, hEvents _ hA, sub_self])
  have hHm : Measurable H := hH.mono (pathFiltration.le s) le_rfl
  have hHS : ∀ p, H (S p) = H p := by
    have hH' : Measurable[MeasurableSpace.comap S inferInstance, inferInstance] H :=
      pathFiltration_eq_comap_stopPathAtTime (E := E) s ▸ hH
    exact fun p => hH'.factorsThrough (stopPathAtTime_idempotent s p)
  have he := integral_mul_eq_sub_map_withDensity hS hf hHm hBound
  rw [hMap, sub_self] at he
  simp only [hHS, f, Pi.sub_apply, mul_sub] at he
  rw [integral_sub (hF.bdd_mul hHm.aestronglyMeasurable (Eventually.of_forall hBound))
    (hG.bdd_mul hHm.aestronglyMeasurable (Eventually.of_forall hBound))] at he
  exact sub_eq_zero.mp he

end TestFunctions

end ISDE
