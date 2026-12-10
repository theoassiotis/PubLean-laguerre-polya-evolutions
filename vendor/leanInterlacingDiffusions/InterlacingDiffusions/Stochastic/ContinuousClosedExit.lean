module
public import LaguerreEvolution.Internal.BoundedClosedExitTime
public import Mathlib.Probability.Process.Stopping
import Mathlib.Tactic
/-! The literal bounded closed exit is a genuine stopping time when every sample
path of the strongly adapted sensor is continuous. This uses the actual
countable closed-prefix detector in the bundled LaguerreEvolution library.
No usual conditions or completed/right-continuous filtration is required. The
all-sample continuity premise is essential: no assertion about the unchanged
raw clock from only almost-sure continuity is made. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic


theorem boundedClosedExitTime_le_iff_closedPrefixEvent_of_continuous {Ω : Type*} (f : ℝ≥0 → Ω → ℝ) (T s : ℝ≥0) (hs : s < T)
    (ω : Ω) (hc : Continuous (fun t => f t ω)) :
    boundedClosedExitTime f T ω ≤ s ↔ ω ∈ closedPrefixEvent f s := by
  rw [closedPrefixEvent_iff f s ω hc]
  constructor
  · intro hτ
    exact ⟨boundedClosedExitTime f T ω, hτ,
      boundedClosedExitTime_touch f T ω hc (hτ.trans_lt hs)⟩
  · rintro ⟨u, hus, hfu⟩
    exact (show boundedClosedExitTime f T ω ≤ u from
      csInf_le ⟨0, fun _ _ => bot_le⟩ (Or.inl ⟨hus.trans hs.le, hfu⟩)).trans hus

theorem boundedClosedExitTime_isStoppingTime_of_continuous {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (f : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted ℱ f)
    (hc : ∀ ω, Continuous (fun t => f t ω)) (T : ℝ≥0) :
    IsStoppingTime ℱ (fun ω => (boundedClosedExitTime f T ω : WithTop ℝ≥0)) := by
  intro s
  have heq : {ω | (boundedClosedExitTime f T ω : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0)} =
      {ω | boundedClosedExitTime f T ω ≤ s} := by
    ext ω
    exact WithTop.coe_le_coe
  rw [heq]
  by_cases hs : s < T
  · have hdet : {ω | boundedClosedExitTime f T ω ≤ s} = closedPrefixEvent f s := by
      ext ω
      exact boundedClosedExitTime_le_iff_closedPrefixEvent_of_continuous f T s hs ω (hc ω)
    rw [hdet]
    exact closedPrefixEvent_measurable ℱ f ha s
  · have hcap : {ω | boundedClosedExitTime f T ω ≤ s} = univ := by
      ext ω
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      exact (boundedClosedExitTime_le f T ω).trans (le_of_not_gt hs)
    rw [hcap]
    exact MeasurableSet.univ

theorem boundedClosedExitTime_measurable_of_continuous {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (f : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted ℱ f)
    (hc : ∀ ω, Continuous (fun t => f t ω)) (T : ℝ≥0) :
    Measurable[ℱ T] (fun ω => (boundedClosedExitTime f T ω : WithTop ℝ≥0)) := by
  exact (boundedClosedExitTime_isStoppingTime_of_continuous ℱ f ha hc T).measurable_of_le
    (fun ω => WithTop.coe_le_coe.mpr (boundedClosedExitTime_le f T ω))

end InterlacingDiffusions.Stochastic
