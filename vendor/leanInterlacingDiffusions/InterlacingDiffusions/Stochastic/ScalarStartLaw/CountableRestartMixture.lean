module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-! Exact initial mixtures of independent future paths for countably
valued initial states. -/

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- Choosing a measurable coordinate by a measurable countable index
preserves sample measurability. -/
theorem measurable_countable_select {Ω J E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSpace E]
    [Countable J] [MeasurableSingletonClass J]
    {i : Ω → J} (hi : Measurable i) {X : J → Ω → E}
    (hX : ∀ j, Measurable (X j)) : Measurable (fun ω => X (i ω) ω) :=
  (measurable_from_prod_countable_right
    (f := fun q : J × Ω => X q.1 q.2) hX).comp (hi.prodMk measurable_id)

/-- Under any event in the initial sigma algebra, a countably
parametrized independent future family has the actual mixture law. -/
theorem countable_select_map_restrict_eq_bind {Ω J E : Type*}
    {m m₀ : MeasurableSpace Ω} [MeasurableSpace J] [MeasurableSpace E]
    [Countable J] [MeasurableSingletonClass J]
    {P : @Measure Ω m} [IsProbabilityMeasure P]
    (h₀ : m₀ ≤ m) {i : Ω → J} (hi : Measurable[m₀] i)
    {X : J → Ω → E} (hX : ∀ j, Measurable[m] (X j))
    (hind : ∀ j, Indep m₀ (MeasurableSpace.comap (X j) inferInstance) P)
    {A : Set Ω} (hA : MeasurableSet[m₀] A) :
    @Measure.map Ω E m _ (fun ω => X (i ω) ω) (@Measure.restrict Ω m P A) =
      (@Measure.map Ω J m _ i (@Measure.restrict Ω m P A)).bind
        (fun j => @Measure.map Ω E m _ (X j) P) := by
  let : MeasurableSpace Ω := m
  have hi' : Measurable[m] i := hi.mono h₀ le_rfl
  have hM : Measurable[m] (fun ω => X (i ω) ω) := measurable_countable_select hi' hX
  apply Measure.ext
  intro S hS
  rw [Measure.map_apply hM hS,Measure.restrict_apply (hM hS),
    Measure.bind_apply hS (measurable_of_countable _).aemeasurable,
    lintegral_countable']
  let D (j : J) : Set Ω := (i ⁻¹' {j} ∩ A) ∩ X j ⁻¹' S
  have hD₀ (j : J) : MeasurableSet[m₀] (i ⁻¹' {j} ∩ A) :=
    (hi (measurableSet_singleton j)).inter hA
  have hD (j : J) : MeasurableSet[m] (D j) :=
    (h₀ _ (hD₀ j)).inter (hX j hS)
  have hUnion : ((fun ω => X (i ω) ω) ⁻¹' S) ∩ A = ⋃ j, D j := by
    ext ω
    simp only [mem_inter_iff,mem_preimage,mem_iUnion,D,mem_singleton_iff]
    constructor
    · rintro ⟨hs,ha⟩
      exact ⟨i ω,⟨rfl,ha⟩,hs⟩
    · rintro ⟨j,⟨rfl,ha⟩,hs⟩
      exact ⟨hs,ha⟩
  have hdis : Pairwise (fun j k => Disjoint (D j) (D k)) := by
    intro j k hjk
    refine disjoint_left.mpr ?_
    intro ω hj hk
    exact hjk ((mem_singleton_iff.mp hj.1.1).symm.trans (mem_singleton_iff.mp hk.1.1))
  rw [hUnion,measure_iUnion hdis hD]
  apply tsum_congr
  intro j
  rw [Measure.map_apply (hX j) hS,Measure.map_apply hi' (measurableSet_singleton j),
    Measure.restrict_apply (hi' (measurableSet_singleton j)),mul_comm]
  exact ((hind j).indepSet_of_measurableSet (hD₀ j) ⟨S,hS,rfl⟩).measure_inter_eq_mul

end InterlacingDiffusions.Stochastic.ScalarStartLaw
