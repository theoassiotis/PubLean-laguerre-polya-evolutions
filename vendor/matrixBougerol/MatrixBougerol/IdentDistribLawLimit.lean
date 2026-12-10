module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! Two-space law convergence and identification from actual constant laws.
These are generic probability bridges, not source stationarity producers. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace MatrixBougerol.IdentDistribLawLimit

/-- Equal laws at each index transfer convergence in distribution across
probability spaces, without any coupling or pathwise limit on the first. -/
theorem tendstoInDistribution_of_identDistrib
    {ι Ω Ω' E : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {l : Filter ι} (F : ι → Ω → E) (G : ι → Ω' → E) (Z : Ω' → E)
    (hFG : ∀ i, IdentDistrib (F i) (G i) P Q)
    (hG : TendstoInDistribution G l Z (fun _ => Q) Q) :
    TendstoInDistribution F l Z (fun _ => P) Q := by
  refine ⟨fun i => (hFG i).aemeasurable_fst, hG.aemeasurable_limit, ?_⟩
  apply hG.tendsto.congr'
  exact Eventually.of_forall fun i => Subtype.ext (hFG i).map_eq.symm

/-- A convergent family whose every marginal is an independently specified
probability measure has that same limiting law. Actual stationarity must
supply the marginal equalities; this lemma does not assert invariance. -/
theorem map_limit_eq_of_constant_laws
    {ι Ω Ω' E : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [HasOuterApproxClosed E]
    {l : Filter ι} [l.NeBot] (F : ι → Ω → E) (Z : Ω' → E)
    (π : Measure E) [IsProbabilityMeasure π]
    (hπ : ∀ i, IdentDistrib (F i) (id : E → E) P π)
    (hZ : TendstoInDistribution F l Z (fun _ => P) Q) : Q.map Z = π := by
  have hconstant : TendstoInDistribution F l (id : E → E) (fun _ => P) π :=
    tendstoInDistribution_of_identDistrib F (fun _ => id) id hπ
      (tendstoInDistribution_const measurable_id.aemeasurable)
  simpa only [Measure.map_id] using tendstoInDistribution_unique F hZ hconstant

end MatrixBougerol.IdentDistribLawLimit
