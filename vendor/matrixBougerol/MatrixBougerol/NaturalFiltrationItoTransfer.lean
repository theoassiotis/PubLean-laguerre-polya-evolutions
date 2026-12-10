module

public import MatrixBougerol.FiniteBrownianFiltration
public import MatrixBougerol.ItoFiltrationIndependence

/-!
# Actual local-integral transfer from a finite driver's natural filtration

The original Brownian family and continuous integrands are kept literally
the same. Ambient increment-past independence descends to the natural
filtration, and the proved filtration-independence theorem identifies the
actual canonical integrals on one almost-sure event for all times.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal
open MatrixBougerol.FiniteBrownianFiltration
open MatrixBougerol.ItoFiltrationIndependence

namespace MatrixBougerol.NaturalFiltrationItoTransfer

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {D : ι → ℝ≥0 → Ω → ℝ}

/-- A finite vector's literal natural filtration is below every filtration
making all its coordinates adapted. No independence is used here. -/
theorem naturalFiltration_le (mD : ∀ i t, Measurable (D i t))
    (ℱ : Filtration ℝ≥0 mΩ) (hDa : ∀ i, StronglyAdapted ℱ (D i)) (t : ℝ≥0) :
    naturalFiltration mD t ≤ ℱ t := by
  change (⨆ s ≤ t, MeasurableSpace.comap (fun ω i => D i s ω) inferInstance) ≤ ℱ t
  refine iSup₂_le fun s hst => ?_
  have hs : StronglyMeasurable[ℱ s] (fun ω i => D i s ω) := by
    let : MeasurableSpace Ω := ℱ s
    exact (Measurable.of_eval fun i => (hDa i s).measurable).stronglyMeasurable
  exact hs.measurable.comap_le.trans (ℱ.mono hst)

/-- Natural adaptation transfers to the original ambient filtration. -/
theorem stronglyAdapted_transfer {E : Type*} [TopologicalSpace E]
    (mD : ∀ i t, Measurable (D i t)) (ℱ : Filtration ℝ≥0 mΩ)
    (hDa : ∀ i, StronglyAdapted ℱ (D i))
    (X : ℝ≥0 → Ω → E) (hXa : StronglyAdapted (naturalFiltration mD) X) :
    StronglyAdapted ℱ X := fun t => (hXa t).mono (naturalFiltration_le mD ℱ hDa t)

/-- Ambient increment-past independence gives natural increment-past
independence without assuming independence between entire driver paths. -/
theorem natural_increment_indep {P : Measure Ω}
    (mD : ∀ i t, Measurable (D i t)) (ℱ : Filtration ℝ≥0 mΩ)
    (hDa : ∀ i, StronglyAdapted ℱ (D i))
    (hInd : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => D i t ω - D i s ω) inferInstance) (ℱ s) P)
    (i : ι) (s t : ℝ≥0) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω => D i t ω - D i s ω) inferInstance)
      (naturalFiltration mD s) P :=
  indep_of_indep_of_le_right (hInd i s t hst) (naturalFiltration_le mD ℱ hDa s)

/-- The same actual canonical local integral in the natural and ambient
filtrations, with no moment or amplitude hypothesis on the integrand. -/
theorem continuousLocalIto_transfer {P : Measure Ω} [IsProbabilityMeasure P]
    (hD : ∀ i, IsBrownianReal (D i) P) (mD : ∀ i t, Measurable (D i t))
    (ℱ : Filtration ℝ≥0 mΩ) (hDa : ∀ i, StronglyAdapted ℱ (D i))
    (hInd : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => D i t ω - D i s ω) inferInstance) (ℱ s) P)
    (i : ι) (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted (naturalFiltration mD) K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) :
    ∀ᵐ ω ∂P, ∀ t,
      continuousLocalIto (hD i) (naturalFiltration mD) (stronglyAdapted_coordinate mD i)
        (natural_increment_indep mD ℱ hDa hInd i) K hKa hKc t ω =
      continuousLocalIto (hD i) ℱ (hDa i) (hInd i) K
        (stronglyAdapted_transfer mD ℱ hDa K hKa) hKc t ω :=
  continuousLocalIto_filtration_independent (hD i) (naturalFiltration mD) ℱ
    (stronglyAdapted_coordinate mD i) (hDa i) (natural_increment_indep mD ℱ hDa hInd i) (hInd i)
    K hKa (stronglyAdapted_transfer mD ℱ hDa K hKa) hKc

/-- Finite actual integral families transfer on one common all-time event. -/
theorem finite_sum_transfer {P : Measure Ω} [IsProbabilityMeasure P]
    (hD : ∀ i, IsBrownianReal (D i) P) (mD : ∀ i t, Measurable (D i t))
    (ℱ : Filtration ℝ≥0 mΩ) (hDa : ∀ i, StronglyAdapted ℱ (D i))
    (hInd : ∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => D i t ω - D i s ω) inferInstance) (ℱ s) P)
    (K : ι → ℝ≥0 → Ω → ℝ) (hKa : ∀ i, StronglyAdapted (naturalFiltration mD) (K i))
    (hKc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => K i t ω)) :
    ∀ᵐ ω ∂P, ∀ t,
      (∑ i, continuousLocalIto (hD i) (naturalFiltration mD) (stronglyAdapted_coordinate mD i)
        (natural_increment_indep mD ℱ hDa hInd i) (K i) (hKa i) (hKc i) t ω) =
      ∑ i, continuousLocalIto (hD i) ℱ (hDa i) (hInd i) (K i)
        (stronglyAdapted_transfer mD ℱ hDa (K i) (hKa i)) (hKc i) t ω := by
  filter_upwards [ae_all_iff.mpr fun i => continuousLocalIto_transfer
    hD mD ℱ hDa hInd i (K i) (hKa i) (hKc i)] with ω hω
  intro t
  exact Finset.sum_congr rfl fun i _ => hω i t

end MatrixBougerol.NaturalFiltrationItoTransfer
