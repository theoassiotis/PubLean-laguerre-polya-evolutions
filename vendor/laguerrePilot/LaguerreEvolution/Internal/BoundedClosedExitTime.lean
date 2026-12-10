module

public import LaguerreEvolution.Internal.ClosedPrefixDetection
public import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic

/-! Raw bounded closed exits and their actual continuous-path properties.
No exact stopping-time property of the raw exit function is asserted. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace LaguerreGeneral.Internal

noncomputable def boundedClosedExitTime {Ω : Type*} (f : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  sInf ({s | s ≤ T ∧ f s ω ≤ 0} ∪ {T})

lemma boundedClosedExitTime_le {Ω : Type*} (f : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    boundedClosedExitTime f T ω ≤ T := by
  apply csInf_le ⟨0, fun _ _ => bot_le⟩
  exact Or.inr (mem_singleton T)

lemma boundedClosedExitTime_before {Ω : Type*} (f : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (ω : Ω) (s : ℝ≥0) (hs : s < boundedClosedExitTime f T ω) :
    0 < f s ω := by
  by_contra! h
  have hm : s ∈ ({r | r ≤ T ∧ f r ω ≤ 0} ∪ {T}) :=
    Or.inl ⟨hs.le.trans (boundedClosedExitTime_le f T ω), h⟩
  have hr : boundedClosedExitTime f T ω ≤ s := csInf_le ⟨0, fun _ _ => bot_le⟩ hm
  exact (not_le_of_gt hs) hr

lemma boundedClosedExitTime_touch {Ω : Type*} (f : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (ω : Ω) (hc : Continuous (fun s => f s ω))
    (hT : boundedClosedExitTime f T ω < T) :
    f (boundedClosedExitTime f T ω) ω ≤ 0 := by
  have hclosed : IsClosed ({s | s ≤ T ∧ f s ω ≤ 0} ∪ {T}) :=
    (isClosed_Iic.inter (isClosed_Iic.preimage hc)).union isClosed_singleton
  have hm := hclosed.csInf_mem ⟨T, Or.inr (mem_singleton T)⟩ ⟨0, fun _ _ => bot_le⟩
  rcases hm with hm | hm
  · exact hm.2
  · exact False.elim ((ne_of_lt hT) (mem_singleton_iff.mp hm))

end LaguerreGeneral.Internal
