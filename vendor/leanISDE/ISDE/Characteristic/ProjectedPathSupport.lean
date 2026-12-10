import ISDE.Characteristic.FiniteEmbeddedPaths
import ISDE.Characteristic.CanonicalLogDerivative

/-! The projected path law preserves simultaneous strictness and
absolute summability of every interaction series. -/

open Filter Finset MeasureTheory Set
open scoped BigOperators NNReal

namespace ISDE

private theorem measurableSet_pathStaysIn_open {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] {U : Set E} (hU : IsOpen U) :
    MeasurableSet {p : Path E | ∀ t, p t ∈ U} := by
  have he : {p : Path E | ∀ t, p t ∈ U} =
      {p : Path E | p 0 ∈ U} ∩ {p : Path E | ∀ t > 0, p t ∈ U} := by
    ext p
    constructor
    · intro h
      exact ⟨h 0, fun t _ => h t⟩
    · rintro ⟨h₀,hp⟩ t
      rcases eq_zero_or_pos t with rfl | ht
      · exact h₀
      · exact hp t ht
  rw [he]
  exact (ContinuousMap.measurable_eval 0 hU.measurableSet).inter
    (Finite.measurableSet_pathStaysIn_open_positive_times hU)

theorem measurableSet_strictProjectedPaths :
    MeasurableSet {p : Path WPlus | ∀ t, IsStrict (p t)} := by
  let C (i : ℕ) (x : WPlus) := x.val i
  have hC (i : ℕ) : Continuous (C i) := (continuous_apply i).comp continuous_subtype_val
  have he : {p : Path WPlus | ∀ t, IsStrict (p t)} =
      (⋂ i : ℕ, {p | ∀ t : Time, 0 < C i (p t)}) ∩
        (⋂ i : ℕ, ⋂ j : ℕ, ⋂ _ : i < j, {p | ∀ t : Time, C j (p t) < C i (p t)}) := by
    ext p
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, IsStrict, StrictAnti, C]
    constructor
    · intro h
      exact ⟨fun i t => (h t).2 i, fun i j hij t => (h t).1 hij⟩
    · rintro ⟨h₁,h₂⟩ t
      exact ⟨fun i j hij => h₂ i j hij t, fun i => h₁ i t⟩
  rw [he]
  refine (MeasurableSet.iInter fun i => measurableSet_pathStaysIn_open
    (U := {x | 0 < C i x}) (isOpen_lt continuous_const (hC i))).inter ?_
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_pathStaysIn_open
      (U := {x | C j x < C i x}) (isOpen_lt (hC j) (hC i))

theorem measurableSet_strictEnhancedPaths :
    MeasurableSet {p : Path OmegaPlus | ∀ t, IsStrict (particles (p t))} :=
  measurableSet_strictProjectedPaths.preimage measurable_projectPath

private def hasBoundedPrefixes (p : Path WPlus) : Prop :=
  ∀ N : ℕ, ∃ M : ℕ, ∀ k : ℕ, ∀ t ≤ (N:Time), ∑ i ∈ range k, (p t).val i ≤ (M:ℝ)

private theorem measurableSet_hasBoundedPrefixes : MeasurableSet {p | hasBoundedPrefixes p} := by
  have he : {p | hasBoundedPrefixes p} =
      ⋂ N : ℕ, ⋃ M : ℕ, ⋂ k : ℕ, ⋂ t : Iic (N:Time),
        {p : Path WPlus | ∑ i ∈ range k, (p t.val).val i ≤ (M:ℝ)} := by
    ext p
    simp only [hasBoundedPrefixes, mem_ofPred_eq, mem_iInter, mem_iUnion, Subtype.forall, Set.mem_Iic]
  rw [he]
  refine MeasurableSet.iInter fun N => MeasurableSet.iUnion fun M => MeasurableSet.iInter fun k => ?_
  apply IsClosed.measurableSet
  refine isClosed_iInter fun t => isClosed_le ?_ continuous_const
  exact continuous_finsetSum _ fun i _ =>
    (continuous_apply i).comp (continuous_subtype_val.comp (continuous_eval_const t.val))

private theorem hasBoundedPrefixes_projectPath (p : Path OmegaPlus) :
    hasBoundedPrefixes (projectPath p) := by
  intro N
  let Γ (t : Time) : ℝ := gamma (p t)
  have hc : Continuous Γ := (continuous_subtype_val.comp continuous_gamma).comp p.continuous
  obtain ⟨D,hD⟩ := (isCompact_Icc : IsCompact (Icc (0:Time) (N:Time))).bddAbove_image hc.continuousOn
  obtain ⟨M,hM⟩ := exists_nat_ge D
  exact ⟨M,fun k t ht => ((p t).property k).trans (hD (mem_image_of_mem Γ ⟨bot_le,ht⟩) |>.trans hM)⟩

/-- All labelled particles and interaction sums are valid on one
full-measure set of projected paths. -/
theorem ae_strict_summable_projectedLaw {μ : ProbabilityMeasure (Path OmegaPlus)}
    (hStrict : ∀ᵐ p ∂μ.toMeasure, ∀ t, IsStrict (particles (p t))) :
    ∀ᵐ p ∂(projectedLaw μ).toMeasure, ∀ t, IsStrict (p t) ∧
      ∀ i, Summable (interaction (p t).val i) := by
  rw [projectedLaw, ProbabilityMeasure.toMeasure_map]
  have hs := (ae_map_iff measurable_projectPath.aemeasurable measurableSet_strictProjectedPaths).mpr hStrict
  have hb : ∀ᵐ p ∂μ.toMeasure.map projectPath, hasBoundedPrefixes p :=
    (ae_map_iff measurable_projectPath.aemeasurable measurableSet_hasBoundedPrefixes).mpr
    (Eventually.of_forall hasBoundedPrefixes_projectPath)
  filter_upwards [hs,hb] with p hp hb t
  refine ⟨hp t,fun i => ?_⟩
  obtain ⟨N,hN⟩ := exists_nat_ge t
  obtain ⟨M,hM⟩ := hb N
  let a : OmegaPlus := ⟨(p t, (M:Time)), fun k => by simpa using hM k t hN⟩
  exact summable_interaction_of_positive a i ((hp t).2 i)

end ISDE
