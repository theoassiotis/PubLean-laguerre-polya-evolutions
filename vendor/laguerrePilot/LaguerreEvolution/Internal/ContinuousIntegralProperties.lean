module

public import LaguerreEvolution.Internal.ContinuousItoVersion
import Mathlib.Tactic

/-! Direct assembly for bounded continuous adapted integrands, moment transfer
to genuine continuous versions, and old finite-process indistinguishability. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace LaguerreGeneral.Internal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

lemma horizonIntegrand_aestronglyMeasurable (ℱ : Filtration ℝ≥0 mΩ) (K : ℝ≥0 → Ω → ℝ)
    (hadp : StronglyAdapted ℱ K) (h2 : ∀ t, MemLp (K t) 2 P)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (T : ℝ≥0) :
    AEStronglyMeasurable (horizonIntegrand K T) (volume.prod P) :=
  aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (predictableStepFunction_memLp_two ℱ K hadp h2 T n).aestronglyMeasurable)
    (predictableStepFunction_tendsto_ae K T hcont)

lemma continuousAdaptedInput_steps_tendsto (ℱ : Filtration ℝ≥0 mΩ) (K : ℝ≥0 → Ω → ℝ)
    (hadp : StronglyAdapted ℱ K) (hcont : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (C T : ℝ≥0) (hbound : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ)) :
    Tendsto (fun n => intervalInputInClosure ℱ P
      (predictableStepCombination ℱ K hadp (boundedAdapted_memLp_two ℱ K hadp C hbound) T n))
      atTop (nhds (continuousAdaptedInput ℱ K hadp hcont C T hbound)) := by
  apply tendsto_subtype_rng.mpr
  obtain ⟨hK, hconv⟩ := horizonIntegrand_L2_approximation ℱ K hadp hcont C T hbound
  exact hconv

variable {B : ℝ≥0 → Ω → ℝ}
variable (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBadp : StronglyAdapted ℱ B)
variable (hind : ∀ s t, s ≤ t →
  Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)

lemma continuousAdapted_integral_steps_tendsto (K : ℝ≥0 → Ω → ℝ)
    (hadp : StronglyAdapted ℱ K) (hcont : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (C T : ℝ≥0) (hbound : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ)) (t : ℝ≥0) :
    Tendsto (fun n => intervalIntegralCombination hB.toIsPreBrownianReal ℱ hind
      (intervalTruncateCombination ℱ P t
        (predictableStepCombination ℱ K hadp (boundedAdapted_memLp_two ℱ K hadp C hbound) T n)))
      atTop (nhds (itoL2Value hB.toIsPreBrownianReal ℱ hBadp hind t
        (continuousAdaptedInput ℱ K hadp hcont C T hbound))) := by
  have h := itoL2Value_tendsto hB.toIsPreBrownianReal ℱ hBadp hind t atTop _ _
    (continuousAdaptedInput_steps_tendsto ℱ K hadp hcont C T hbound)
  simpa only [itoL2Value_on_finite] using h

lemma ito_version_integral_zero (H : predictableL2Closure ℱ P) (M : ℝ≥0 → Ω → ℝ)
    (hMI : ∀ t, M t =ᵐ[P] itoL2Value hB.toIsPreBrownianReal ℱ hBadp hind t H) (t : ℝ≥0) :
    (∫ ω, M t ω ∂P) = 0 := by
  rw [integral_congr_ae ((hMI t).trans
    (itoL2Process_ae_eq_value hB.toIsPreBrownianReal ℱ hBadp hind H t).symm)]
  exact itoL2Process_integral_zero hB.toIsPreBrownianReal ℱ hBadp hind H t

lemma ito_version_energy (H : predictableL2Closure ℱ P) (M : ℝ≥0 → Ω → ℝ)
    (hMI : ∀ t, M t =ᵐ[P] itoL2Value hB.toIsPreBrownianReal ℱ hBadp hind t H) (t : ℝ≥0) :
    (∫ ω, M t ω ^ 2 ∂P) = ∫ z in itoTimeWindow t, H.val z ^ 2 ∂volume.prod P := by
  rw [← itoL2Process_energy hB.toIsPreBrownianReal ℱ hBadp hind H t]
  apply integral_congr_ae
  filter_upwards [(hMI t).trans
    (itoL2Process_ae_eq_value hB.toIsPreBrownianReal ℱ hBadp hind H t).symm] with ω hω
  exact congrArg (fun r : ℝ => r ^ 2) hω

lemma continuous_ito_version_finite_indist (x : PredictableInterval ℱ P →₀ ℝ)
    (M : ℝ≥0 → Ω → ℝ) (hMcont : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hMI : ∀ t, M t =ᵐ[P]
      itoL2Value hB.toIsPreBrownianReal ℱ hBadp hind t (intervalInputInClosure ℱ P x)) :
    M ≡ᵐ[P] finiteIntervalItoProcess B ℱ P x :=
  continuous_process_indistinguishable M (finiteIntervalItoProcess B ℱ P x) hMcont
    (finiteIntervalItoProcess_continuous_paths ℱ hB x) (fun t =>
      (hMI t).trans (finiteIntervalItoProcess_ae_eq_value hB.toIsPreBrownianReal ℱ hBadp hind x t).symm)

lemma exists_continuous_integral_bounded_adapted (K : ℝ≥0 → Ω → ℝ)
    (hadp : StronglyAdapted ℱ K) (hcont : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (C T : ℝ≥0) (hbound : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ)) :
    ∃ M : ℝ≥0 → Ω → ℝ,
      StronglyAdapted ℱ M ∧ Martingale M ℱ P ∧
        (∀ᵐ ω ∂P, Continuous (fun t => M t ω)) ∧
          (∀ t, MemLp (M t) 2 P) ∧
            (∀ t, M t =ᵐ[P] itoL2Value hB.toIsPreBrownianReal ℱ hBadp hind t
              (continuousAdaptedInput ℱ K hadp hcont C T hbound)) ∧
              (∀ S, AEStronglyMeasurable (horizonIntegrand M S) (volume.prod P)) ∧
                ∀ t, (∫ ω, M t ω ∂P) = 0 ∧
                  (∫ ω, M t ω ^ 2 ∂P) =
                    ∫ z in itoTimeWindow t, horizonIntegrand K T z ^ 2 ∂volume.prod P := by
  let H := continuousAdaptedInput ℱ K hadp hcont C T hbound
  obtain ⟨M, hMadp, hMmart, hMcont, hM2, hMI⟩ := exists_continuous_ito_version hB ℱ hBadp hind H
  refine ⟨M, hMadp, hMmart, hMcont, hM2, hMI,
    horizonIntegrand_aestronglyMeasurable ℱ M hMadp hM2 hMcont, ?_⟩
  intro t
  refine ⟨ito_version_integral_zero hB ℱ hBadp hind H M hMI t, ?_⟩
  calc
    _ = ∫ z in itoTimeWindow t, H.val z ^ 2 ∂volume.prod P :=
      ito_version_energy hB ℱ hBadp hind H M hMI t
    _ = _ := by
      apply setIntegral_congr_ae (itoTimeWindow_measurable t)
      filter_upwards [continuousAdaptedInput_coeFn ℱ K hadp hcont C T hbound] with z hz _
      exact congrArg (fun r : ℝ => r ^ 2) hz

end LaguerreGeneral.Internal
