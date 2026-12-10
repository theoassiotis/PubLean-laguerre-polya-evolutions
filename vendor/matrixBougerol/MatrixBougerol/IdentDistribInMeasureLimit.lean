module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! Equality in law is preserved by convergence in measure on two probability
spaces. This is a probability bridge only; it asserts no SDE law theorem. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace MatrixBougerol.IdentDistribInMeasureLimit

/-- Identically distributed approximants have identically distributed limits,
even when the approximants live on different probability spaces. -/
theorem identDistrib_of_tendstoInMeasure
    {Ω Ω' E : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E] [HasOuterApproxClosed E]
    (F : ℕ → Ω → E) (G : ℕ → Ω' → E) (X : Ω → E) (Y : Ω' → E)
    (hFG : ∀ n, IdentDistrib (F n) (G n) P Q)
    (hF : TendstoInMeasure P F atTop X) (hG : TendstoInMeasure Q G atTop Y) :
    IdentDistrib X Y P Q := by
  have hFD := hF.tendstoInDistribution (fun n => (hFG n).aemeasurable_fst)
  have hGD := hG.tendstoInDistribution (fun n => (hFG n).aemeasurable_snd)
  have hFY : TendstoInDistribution F atTop Y (fun _ => P) Q := by
    refine ⟨hFD.forall_aemeasurable, hGD.aemeasurable_limit, ?_⟩
    apply hGD.tendsto.congr'
    exact Eventually.of_forall fun n => Subtype.ext (hFG n).map_eq.symm
  exact ⟨hFD.aemeasurable_limit, hGD.aemeasurable_limit,
    tendstoInDistribution_unique F hFD hFY⟩

end MatrixBougerol.IdentDistribInMeasureLimit
