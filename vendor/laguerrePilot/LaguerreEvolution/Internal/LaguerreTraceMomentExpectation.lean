module

public import LaguerreEvolution.Internal.LaguerreTraceExit
import Mathlib.Tactic

/-! Actual trace-power integrability, continuous expectations and time
interchange at the raw trace exit. No state moment input is assumed. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

lemma laguerre_trace_exit_cap {Ω : Type*} (n : ℕ) (W : ℝ)
    (X : ℝ≥0 → Ω → Fin n → ℝ) (T : ℝ≥0) (ω : Ω)
    (hc : Continuous (fun t => X t ω)) (h0 : laguerreTrace n (X 0 ω) ≤ W)
    (s : ℝ≥0) (hs : s ≤ boundedClosedExitTime (fun t ω => W-laguerreTrace n (X t ω)) T ω) :
    laguerreTrace n (X s ω) ≤ W := by
  have hh := boundedClosedExitTime_nonneg_through (fun t ω => W-laguerreTrace n (X t ω)) T ω
    (continuous_const.sub ((laguerreTrace_continuous n).comp hc)) (sub_nonneg.mpr h0) s hs
  exact sub_nonneg.mp hh

lemma laguerre_trace_stopped_moment_expectation
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    (n : ℕ) (W : ℝ) (hW : 0 ≤ W) (ℱ : Filtration ℝ≥0 mΩ)
    (X : ℝ≥0 → Ω → Fin n → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P,Continuous (fun t => X t ω))
    (hX : ∀ᵐ ω ∂P,∀ t i,0 ≤ X t ω i)
    (h0 : ∀ᵐ ω ∂P,laguerreTrace n (X 0 ω) ≤ W) (T : ℝ≥0) (k : ℕ) :
    let ρ := boundedClosedExitTime (fun t ω => W-laguerreTrace n (X t ω)) T
    (∀ t,Integrable (fun ω => (laguerreTrace n (X (min t (ρ ω)) ω))^k) P) ∧
    Continuous (fun t => ∫ ω,(laguerreTrace n (X (min t (ρ ω)) ω))^k ∂P) ∧
    ∀ t : ℝ≥0, Integrable (fun ω => ∫ r in Ioc (0 : ℝ) (t : ℝ),
      (laguerreTrace n (X (min r.toNNReal (ρ ω)) ω))^k) P ∧
      (∫ ω,(∫ r in Ioc (0 : ℝ) (t : ℝ),(laguerreTrace n (X (min r.toNNReal (ρ ω)) ω))^k) ∂P)=
        ∫ r in Ioc (0 : ℝ) (t : ℝ),∫ ω,(laguerreTrace n (X (min r.toNNReal (ρ ω)) ω))^k ∂P := by
  dsimp only
  let f := fun t ω => W-laguerreTrace n (X t ω)
  let ρ := boundedClosedExitTime f T
  let U := fun t ω => (laguerreTrace n (X (min t (ρ ω)) ω))^k
  have hfa : StronglyAdapted ℱ f := fun t =>
    stronglyMeasurable_const.sub ((laguerreTrace_continuous n).comp_stronglyMeasurable (hXa t))
  have hfc : ∀ᵐ ω ∂P,Continuous (fun t => f t ω) :=
    hXc.mono fun _ hc => continuous_const.sub ((laguerreTrace_continuous n).comp hc)
  have hm (t) : AEStronglyMeasurable (U t) P :=
    ((laguerreTrace_continuous n).comp_aestronglyMeasurable
      (closed_exit_stopped_vector_aestronglyMeasurable ℱ f hfa hfc n X hXa hXc T t)).pow k
  have hc : ∀ᵐ ω ∂P,Continuous (fun t => U t ω) :=
    hXc.mono fun _ hc => (((laguerreTrace_continuous n).comp hc).comp (continuous_id.min continuous_const)).pow k
  let C : ℝ≥0 := Real.toNNReal (W^k)
  have hC : (C : ℝ)=W^k := Real.coe_toNNReal _ (pow_nonneg hW _)
  have hb : ∀ᵐ ω ∂P,∀ t,‖U t ω‖ ≤ (C : ℝ) := by
    filter_upwards [hXc,hX,h0] with ω hc hx h0ω t
    have hs := laguerreTrace_nonneg n _ (hx (min t (ρ ω)))
    have ht := laguerre_trace_exit_cap n W X T ω hc h0ω (min t (ρ ω)) (min_le_right _ _)
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hs _),hC]
    exact pow_le_pow_left₀ hs ht k
  have hi (t) : Integrable (U t) P := (integrable_const (C : ℝ)).mono' (hm t) (hb.mono fun _ h => h t)
  exact ⟨hi,bounded_process_expectation_continuous U hm hc C hb,bounded_process_time_expectation U hm hc C hb⟩

end LaguerreGeneral.Internal
