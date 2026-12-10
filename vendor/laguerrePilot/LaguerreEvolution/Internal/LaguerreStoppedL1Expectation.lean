module

public import LaguerreEvolution.Internal.ClosedExitStoppedProcessControl
import Mathlib.Tactic

/-! Stopped finite-vector L¹ expectations from actual compact trace-exit
caps. Adaptation of the unstopped state is retained on the original basis. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

lemma trace_cap_closed_exit_l1_expectation_and_time_integral
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (f : ℝ≥0 → Ω → ℝ) (hfa : StronglyAdapted ℱ f)
    (hfc : ∀ᵐ ω ∂P,Continuous (fun t => f t ω))
    (n : ℕ) (R : ℝ) (hR : 0 ≤ R) (X Y : ℝ≥0 → Ω → Fin n → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P,Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P,Continuous (fun t => Y t ω)) (T : ℝ≥0)
    (hX : ∀ᵐ ω ∂P,∀ s,X (min s (boundedClosedExitTime f T ω)) ω ∈
      Icc (0 : Fin n → ℝ) (fun _ => R))
    (hY : ∀ᵐ ω ∂P,∀ s,Y (min s (boundedClosedExitTime f T ω)) ω ∈
      Icc (0 : Fin n → ℝ) (fun _ => R)) :
    (∀ t,Integrable (fun ω => ∑ i,
      |X (min t (boundedClosedExitTime f T ω)) ω i-Y (min t (boundedClosedExitTime f T ω)) ω i|) P) ∧
    Continuous (fun t => ∫ ω,∑ i,
      |X (min t (boundedClosedExitTime f T ω)) ω i-Y (min t (boundedClosedExitTime f T ω)) ω i| ∂P) ∧
    ∀ S : ℝ≥0,Integrable (fun ω => ∫ r in Ioc (0 : ℝ) (S : ℝ),∑ i,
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
  have hZc : ∀ᵐ ω ∂P,Continuous (fun t => Z t ω) :=
    hXc.mono fun _ hc => hc.comp (continuous_id.min continuous_const)
  have hWc : ∀ᵐ ω ∂P,Continuous (fun t => W t ω) :=
    hYc.mono fun _ hc => hc.comp (continuous_id.min continuous_const)
  have hc := vector_l1_distance_continuous_paths P n Z W hZc hWc
  let C : ℝ≥0 := Real.toNNReal ((n : ℝ)*R)
  have hC : (C : ℝ)=(n : ℝ)*R := Real.coe_toNNReal _ (by positivity)
  have hb : ∀ᵐ ω ∂P,∀ t,‖U t ω‖ ≤ (C : ℝ) := by
    filter_upwards [hX,hY] with ω hx hy t
    rw [Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _),hC]
    calc
      _ ≤ ∑ _i : Fin n,R := by
        apply Finset.sum_le_sum
        intro i _
        have hx0 : (0 : ℝ) ≤ Z t ω i := (hx t).1 i
        have hx1 : Z t ω i ≤ R := (hx t).2 i
        have hy0 : (0 : ℝ) ≤ W t ω i := (hy t).1 i
        have hy1 : W t ω i ≤ R := (hy t).2 i
        rw [abs_le]
        exact ⟨by linarith only [hx0,hy1],by linarith only [hx1,hy0]⟩
      _ = _ := by simp
  have hi (t) : Integrable (U t) P := (integrable_const (C : ℝ)).mono' (hm t)
    (hb.mono fun _ h => h t)
  exact ⟨hi,bounded_process_expectation_continuous U hm hc C hb,
    bounded_process_time_expectation U hm hc C hb⟩

end LaguerreGeneral.Internal
