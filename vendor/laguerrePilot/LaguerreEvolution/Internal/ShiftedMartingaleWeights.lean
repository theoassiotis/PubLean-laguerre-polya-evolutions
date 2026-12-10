module

public import LaguerreEvolution.Internal.ItoTimeShiftBase
public import LaguerreEvolution.Internal.ClosedExitStoppingApproximation
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.Tactic

/-! Deterministic-time martingale increments and initial-event weighting in
the ORIGINAL shifted filtration; actual bounded closed-exit means follow. -/

public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open LaguerreGeneral.Internal.ItoTimeShift
namespace LaguerreGeneral.Internal

lemma martingale_initial_indicator
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M ℱ P)
    (A : Set Ω) (hA : MeasurableSet[ℱ 0] A) :
    Martingale (fun t => A.indicator (M t)) ℱ P := by
  refine ⟨fun t => (hM.stronglyMeasurable t).indicator ((ℱ.mono bot_le) _ hA),?_⟩
  intro s t hst
  apply (condExp_indicator (hM.integrable t) ((ℱ.mono bot_le) _ hA)).trans
  filter_upwards [hM.2 s t hst] with ω he
  by_cases hh : ω ∈ A
  · simpa only [indicator_of_mem hh] using he
  · simp only [indicator_of_notMem hh]

lemma martingale_deterministic_shift_increment
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M ℱ P) (r : ℝ≥0) :
    Martingale (fun t ω => M (r+t) ω-M r ω) (shiftedFiltration ℱ r) P := by
  have hs : Martingale (fun t => M (r+t)) (shiftedFiltration ℱ r) P :=
    ⟨fun t => hM.stronglyMeasurable (r+t),fun s t hst => hM.2 (r+s) (r+t) (add_le_add le_rfl hst)⟩
  have h0 : StronglyMeasurable[shiftedFiltration ℱ r 0] (M r) := by
    change StronglyMeasurable[ℱ (r+0)] (M r)
    rw [add_zero]
    exact hM.stronglyMeasurable r
  exact hs.sub (martingale_const_fun _ _ h0 (hM.integrable r))

lemma shifted_weighted_martingale_closed_exit_mean
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M ℱ P)
    (hMc : ∀ᵐ ω ∂P,Continuous (fun t => M t ω)) (r : ℝ≥0)
    (A : Set Ω) (hA : MeasurableSet[ℱ r] A)
    (f : ℝ≥0 → Ω → ℝ) (hfa : StronglyAdapted (shiftedFiltration ℱ r) f)
    (hfc : ∀ᵐ ω ∂P,Continuous (fun t => f t ω)) (T : ℝ≥0) :
    Integrable (fun ω => A.indicator
      (fun ω => M (r+boundedClosedExitTime f T ω) ω-M r ω) ω) P ∧
    (∫ ω,A.indicator (fun ω => M (r+boundedClosedExitTime f T ω) ω-M r ω) ω ∂P)=0 := by
  let N := fun t => A.indicator (fun ω => M (r+t) ω-M r ω)
  have hA0 : MeasurableSet[shiftedFiltration ℱ r 0] A := by
    change MeasurableSet[ℱ (r+0)] A
    rw [add_zero]
    exact hA
  have hNm : Martingale N (shiftedFiltration ℱ r) P := martingale_initial_indicator _ _
    (martingale_deterministic_shift_increment ℱ M hM r) A hA0
  have hNc : ∀ᵐ ω ∂P,Continuous (fun t => N t ω) := by
    filter_upwards [hMc] with ω hc
    by_cases hh : ω ∈ A
    · simpa only [N,indicator_of_mem hh,Function.comp_def,Pi.sub_def,Pi.add_def,id_eq] using
        (hc.comp (continuous_const.add continuous_id)).sub continuous_const
    · simpa only [N,indicator_of_notMem hh] using (continuous_const : Continuous (fun _ : ℝ≥0 => (0 : ℝ)))
  obtain ⟨hi,_hl,he⟩ := continuous_martingale_closed_exit_mean (shiftedFiltration ℱ r) f hfa hfc N hNm hNc T
  refine ⟨hi,he.trans ?_⟩
  have hz : N 0=(fun _ => (0 : ℝ)) := by
    funext ω
    dsimp only [N]
    simp [add_zero]
  rw [hz,integral_zero]

end LaguerreGeneral.Internal
