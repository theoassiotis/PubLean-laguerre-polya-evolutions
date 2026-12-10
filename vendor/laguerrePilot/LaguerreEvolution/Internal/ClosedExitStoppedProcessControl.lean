module

public import LaguerreEvolution.Internal.ClosedExitClockControl
public import LaguerreEvolution.Internal.VectorL1Expectation
import Mathlib.Tactic

/-! Actual raw-closed-exit stopped state measurability and bounded time/mean
control. No raw stopping-time or stopped-adaptation hypothesis is added. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

lemma closed_exit_stopped_vector_aestronglyMeasurable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (f : ℝ≥0 → Ω → ℝ) (hfa : StronglyAdapted ℱ f)
    (hfc : ∀ᵐ ω ∂P, Continuous (fun t => f t ω))
    (n : ℕ) (X : ℝ≥0 → Ω → Fin n → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (T t : ℝ≥0) :
    AEStronglyMeasurable (fun ω => X (min t (boundedClosedExitTime f T ω)) ω) P := by
  have hm (k : ℕ) : Measurable (fun ω => X (min t (prefixGridExitTime f T k ω)) ω) := by
    have h := measurable_countable_clock_evaluation
      (fun (q : WithTop ℝ≥0) ω => X (min t q.untopA) ω)
      (fun q => ((hXa _).mono (ℱ.le _)).measurable)
      (fun ω => (prefixGridExitTime f T k ω : WithTop ℝ≥0))
      ((prefixGridExitTime_measurable ℱ f hfa T k).mono (ℱ.le T) le_rfl)
      (prefixGridExitTime_countable f T k)
    simpa only [WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe] using h
  apply aestronglyMeasurable_of_tendsto_ae atTop
    (fun k => (hm k).stronglyMeasurable.aestronglyMeasurable)
  filter_upwards [hfc,hXc] with ω hf hx
  exact (hx.tendsto _).comp (tendsto_const_nhds.min (prefixGridExitTime_tendsto f T ω hf))

lemma continuous_martingale_closed_exit_prefix_mean
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (f : ℝ≥0 → Ω → ℝ) (hfa : StronglyAdapted ℱ f)
    (hfc : ∀ᵐ ω ∂P, Continuous (fun t => f t ω))
    (M : ℝ≥0 → Ω → ℝ) (hMm : Martingale M ℱ P)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (T t : ℝ≥0) (ht : t ≤ T) :
    Integrable (fun ω => M (min t (boundedClosedExitTime f T ω)) ω) P ∧
      (∫ ω,M (min t (boundedClosedExitTime f T ω)) ω ∂P)=(∫ ω,M 0 ω ∂P) := by
  obtain ⟨hi,_hl,he⟩ := continuous_martingale_closed_exit_mean ℱ f hfa hfc M hMm hMc t
  simpa only [boundedClosedExitTime_prefix f t T ht] using And.intro hi he

lemma unitCube_closed_exit_l1_expectation_and_time_integral
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (f : ℝ≥0 → Ω → ℝ) (hfa : StronglyAdapted ℱ f)
    (hfc : ∀ᵐ ω ∂P, Continuous (fun t => f t ω))
    (n : ℕ) (X Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hX : ∀ᵐ ω ∂P, ∀ t,X t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (hY : ∀ᵐ ω ∂P, ∀ t,Y t ω ∈ Icc (0 : Fin n → ℝ) 1) (T : ℝ≥0) :
    Continuous (fun t => ∫ ω,∑ i,
      |X (min t (boundedClosedExitTime f T ω)) ω i-Y (min t (boundedClosedExitTime f T ω)) ω i| ∂P) ∧
    ∀ S : ℝ≥0, Integrable (fun ω => ∫ r in Ioc (0 : ℝ) (S : ℝ),∑ i,
      |X (min r.toNNReal (boundedClosedExitTime f T ω)) ω i-
        Y (min r.toNNReal (boundedClosedExitTime f T ω)) ω i|) P ∧
      (∫ ω,(∫ r in Ioc (0 : ℝ) (S : ℝ),∑ i,
        |X (min r.toNNReal (boundedClosedExitTime f T ω)) ω i-
          Y (min r.toNNReal (boundedClosedExitTime f T ω)) ω i|) ∂P)=
      ∫ r in Ioc (0 : ℝ) (S : ℝ),∫ ω,∑ i,
        |X (min r.toNNReal (boundedClosedExitTime f T ω)) ω i-
          Y (min r.toNNReal (boundedClosedExitTime f T ω)) ω i| ∂P := by
  let Z := fun t ω => X (min t (boundedClosedExitTime f T ω)) ω
  let W := fun t ω => Y (min t (boundedClosedExitTime f T ω)) ω
  let U := fun t ω => ∑ i,|Z t ω i-W t ω i|
  have hZm (t) : AEStronglyMeasurable (Z t) P :=
    closed_exit_stopped_vector_aestronglyMeasurable ℱ f hfa hfc n X hXa hXc T t
  have hWm (t) : AEStronglyMeasurable (W t) P :=
    closed_exit_stopped_vector_aestronglyMeasurable ℱ f hfa hfc n Y hYa hYc T t
  have hm (t) : AEStronglyMeasurable (U t) P :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ => continuous_abs.comp_aestronglyMeasurable
      (((continuous_apply i).comp_aestronglyMeasurable (hZm t)).sub
        ((continuous_apply i).comp_aestronglyMeasurable (hWm t)))
  have hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω) :=
    hXc.mono fun _ hc => hc.comp (continuous_id.min continuous_const)
  have hWc : ∀ᵐ ω ∂P, Continuous (fun t => W t ω) :=
    hYc.mono fun _ hc => hc.comp (continuous_id.min continuous_const)
  have hc := vector_l1_distance_continuous_paths P n Z W hZc hWc
  have hb : ∀ᵐ ω ∂P, ∀ t,‖U t ω‖ ≤ ((n : ℝ≥0) : ℝ) := by
    filter_upwards [hX,hY] with ω hx hy t
    have h := unitCube_l1_distance_bound n (Z t ω) (W t ω) (hx _) (hy _)
    change ‖∑ i,|Z t ω i-W t ω i|‖ ≤ (n : ℝ)
    rw [Real.norm_eq_abs,abs_of_nonneg h.1]
    exact h.2
  exact ⟨bounded_process_expectation_continuous U hm hc n hb,
    fun S => bounded_process_time_expectation U hm hc n hb S⟩

end LaguerreGeneral.Internal
