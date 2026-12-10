module

public import LaguerreEvolution.Internal.ClosedExitStoppingApproximation
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.Tactic

/-! Actual bounded closed-exit clock consistency and countable-clock evaluation.
The raw closed exit is not asserted to be an exact stopping time. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace LaguerreGeneral.Internal

lemma measurable_countable_clock_evaluation
    {Ω ι E : Type*} [MeasurableSpace Ω] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace E]
    (X : ι → Ω → E) (hX : ∀ t, Measurable (X t))
    (τ : Ω → ι) (hτ : Measurable τ) (hcount : (Set.range τ).Countable) :
    Measurable (fun ω => X (τ ω) ω) := by
  let : Countable (Set.range τ) := hcount.to_subtype
  have hme : Measurable (fun p : Set.range τ × Ω => X p.1.val p.2) :=
    measurable_from_prod_countable_right fun t => hX t.val
  exact hme.comp ((hτ.subtype_mk (h := fun ω => Set.mem_range_self ω)).prodMk measurable_id)

lemma prefixGridExitTime_measurable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (f : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted ℱ f) (T : ℝ≥0) (k : ℕ) :
    Measurable[ℱ T] (fun ω => (prefixGridExitTime f T k ω : WithTop ℝ≥0)) := by
  exact (prefixGridExitTime_isStoppingTime ℱ f ha T k).measurable_of_le
    (fun ω => WithTop.coe_le_coe.mpr (prefixGridExitTime_le f T k ω))

lemma boundedClosedExitTime_mono {Ω : Type*} (f : ℝ≥0 → Ω → ℝ)
    (S T : ℝ≥0) (hST : S ≤ T) (ω : Ω) :
    boundedClosedExitTime f S ω ≤ boundedClosedExitTime f T ω := by
  apply le_csInf ⟨T,Or.inr (mem_singleton T)⟩
  intro r hr
  rcases hr with ⟨_hrT,hfr⟩ | hr
  · by_cases hrS : r ≤ S
    · exact csInf_le ⟨0,fun _ _ => bot_le⟩ (Or.inl ⟨hrS,hfr⟩)
    · exact (boundedClosedExitTime_le f S ω).trans (le_of_not_ge hrS)
  · rw [mem_singleton_iff.mp hr]
    exact (boundedClosedExitTime_le f S ω).trans hST

lemma boundedClosedExitTime_prefix {Ω : Type*} (f : ℝ≥0 → Ω → ℝ)
    (S T : ℝ≥0) (hST : S ≤ T) (ω : Ω) :
    boundedClosedExitTime f S ω=min S (boundedClosedExitTime f T ω) := by
  apply le_antisymm
  · exact le_min (boundedClosedExitTime_le f S ω) (boundedClosedExitTime_mono f S T hST ω)
  · apply le_csInf ⟨S,Or.inr (mem_singleton S)⟩
    intro r hr
    rcases hr with ⟨hrS,hfr⟩ | hr
    · exact (min_le_right _ _).trans (csInf_le ⟨0,fun _ _ => bot_le⟩
        (Or.inl ⟨hrS.trans hST,hfr⟩))
    · rw [mem_singleton_iff.mp hr]
      exact min_le_left _ _

end LaguerreGeneral.Internal
