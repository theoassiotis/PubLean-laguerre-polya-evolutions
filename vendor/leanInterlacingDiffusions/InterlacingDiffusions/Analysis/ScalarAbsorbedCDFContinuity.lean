module

public import InterlacingDiffusions.Analysis.ScalarDiffusionAbsorbedLaw
public import InterlacingDiffusions.Analysis.ScalarCDFContinuity

/-! Both inclusive cumulative probabilities of the actual full absorbed
scalar law are continuous in positive observation time at interior thresholds. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Function ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarInteriorFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {x : ℝ} {E : ScalarInteriorExhaustion I x}
  (F : ScalarInteriorFamily P B hB ℱ hBa hind a b E)

theorem absorbedLaw_cumulative_continuousAt
    (R : ScalarDiffusionRegularOn a b I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {y t : ℝ} (hy : y ∈ I) (ht : 0 < t) :
    ContinuousAt (fun s : ℝ => (F.absorbedLaw s.toNNReal).real (Iic (y : EReal))) t ∧
    ContinuousAt (fun s : ℝ => (F.absorbedLaw s.toNNReal).real (Ici (y : EReal))) t := by
  have hMeas (s : ℝ) : AEMeasurable (F.absorbedPath s.toNNReal) P :=
    (F.absorbedPath_jointlyMeasurable.comp measurable_prodMk_left).aemeasurable
  have hCont : ∀ᵐ ω ∂P, ContinuousAt (fun s : ℝ => F.absorbedPath s.toNNReal ω) t :=
    (F.absorbedPath_continuous_ae hnull R).mono fun ω h =>
      (h.comp continuous_real_toNNReal).continuousAt
  have hAtom := F.absorbedLaw_singleton_interior R hnull (Real.toNNReal_pos.mpr ht) hy
  exact ⟨measureReal_map_continuousAt_of_frontier_null measurableSet_Iic hMeas hCont
      (measure_mono_null (frontier_Iic_subset _) hAtom),
    measureReal_map_continuousAt_of_frontier_null measurableSet_Ici hMeas hCont
      (measure_mono_null (frontier_Ici_subset _) hAtom)⟩

end InterlacingDiffusions.Stochastic.ScalarInteriorFamily
