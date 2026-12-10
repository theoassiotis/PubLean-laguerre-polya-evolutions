module

public import LaguerreEvolution.Internal.CountableStoppingApproximation
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-! A countable original-filtration detector for a continuous path reaching
the closed half-line on a compact prefix. No raw-path continuity is assumed
for its measurability; agreement is proved on each actual continuous path. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace LaguerreGeneral.Internal

noncomputable def closedPrefixEvent {Ω : Type*} (f : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) : Set Ω :=
  {ω | ∀ m : ℕ, ∃ k : ℕ,
    f (min (TopologicalSpace.denseSeq ℝ≥0 k) t) ω < 1 / ((m : ℝ) + 1)}

lemma closedPrefixEvent_measurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (f : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted ℱ f) (t : ℝ≥0) :
    MeasurableSet[ℱ t] (closedPrefixEvent f t) := by
  simp only [closedPrefixEvent, ofPred_forall, ofPred_exists]
  apply MeasurableSet.iInter
  intro m
  apply MeasurableSet.iUnion
  intro k
  have hf : Measurable[ℱ t] (f (min (TopologicalSpace.denseSeq ℝ≥0 k) t)) :=
    ((ha _).mono (ℱ.mono (min_le_right _ _))).measurable
  exact measurableSet_lt hf measurable_const

lemma closedPrefixEvent_iff {Ω : Type*} (f : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω)
    (hc : Continuous (fun s => f s ω)) :
    ω ∈ closedPrefixEvent f t ↔ ∃ s ≤ t, f s ω ≤ 0 := by
  constructor
  · intro h
    obtain ⟨s, hs, hm⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) t)).exists_isMinOn
      ⟨0, le_rfl, bot_le⟩ hc.continuousOn
    refine ⟨s, hs.2, ?_⟩
    apply ge_of_tendsto' (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    intro m
    obtain ⟨k, hk⟩ := h m
    exact ((isMinOn_iff.mp hm) _ ⟨bot_le, min_le_right _ _⟩).trans hk.le
  · rintro ⟨s, hs, hf⟩ m
    let g := fun r => f (min r t) ω
    have hg : Continuous g := hc.comp (continuous_id.min continuous_const)
    have hgs : g s < 1 / ((m : ℝ) + 1) := by
      dsimp only [g]
      rw [min_eq_left hs]
      exact lt_of_le_of_lt hf (by positivity)
    exact (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open
      (isOpen_Iio.preimage hg) ⟨s, hgs⟩

end LaguerreGeneral.Internal
