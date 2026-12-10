module

public import InterlacingDiffusions.Stochastic.IndependentTiltFiltration
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.MeasureTheory.MeasurableSpace.EventuallyMeasurable

/-! P-null augmentation of an input filtration, using Mathlib's actual
measurable-modulo-filter sigma-algebra. The ambient probability is explicitly
complete. No right-continuity or completeness for a new law Q is asserted. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace InterlacingDiffusions.Stochastic

/-- Add all ambient P-null events to each past sigma-algebra. -/
def nullAugmentedFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [P.IsComplete] : Filtration ℝ≥0 mΩ where
  seq t := eventuallyMeasurableSpace (ℱ t) (ae P)
  mono' := by
    intro s t hst S hS
    obtain ⟨A, hA, hSA⟩ := hS
    exact ⟨A, ℱ.mono hst A hA, hSA⟩
  le' := by
    intro t S hS
    obtain ⟨A, hA, hSA⟩ := hS
    exact (((ℱ.le t A hA).nullMeasurableSet).congr hSA.symm).measurable_of_complete

/-- The original filtration embeds in its P-null augmentation. -/
theorem le_nullAugmentedFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [P.IsComplete] (t : ℝ≥0) :
    ℱ t ≤ nullAugmentedFiltration ℱ P t :=
  le_eventuallyMeasurableSpace

/-- Every P-null event is measurable at initial time; no ambient measurability
premise on that event is needed on this complete basis. -/
theorem nullAugmentedFiltration_null_initial {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [P.IsComplete]
    (N : Set Ω) (hN : P N = 0) : MeasurableSet[nullAugmentedFiltration ℱ P 0] N := by
  change ∃ A, MeasurableSet[ℱ 0] A ∧ N =ᵐ[P] A
  exact ⟨∅, @MeasurableSet.empty Ω (ℱ 0), ae_eq_empty.mpr hN⟩

/-- Independence lifts across a P-null augmentation under any Q≪P. -/
theorem indep_nullAugmentation_of_absolutelyContinuous {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P Q : Measure Ω} (hac : Q ≪ P)
    (m₁ m₂ : MeasurableSpace Ω) (hi : Indep m₁ m₂ Q) :
    Indep m₁ (eventuallyMeasurableSpace m₂ (ae P)) Q := by
  rw [Indep_iff] at hi ⊢
  intro S A hS hA
  obtain ⟨A₀, hA₀, he⟩ := hA
  have heQ : A =ᵐ[Q] A₀ := hac.ae_eq he
  have heInt : S ∩ A =ᵐ[Q] S ∩ A₀ := by
    filter_upwards [heQ] with ω hω
    simp only [mem_inter_iff]
    rw [hω]
  rw [measure_congr heInt, hi S A₀ hS hA₀, measure_congr heQ]

/-- Adapted continuous-input constructions remain adapted on the augmentation. -/
theorem stronglyAdapted_nullAugmentedFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [P.IsComplete]
    (X : ℝ≥0 → Ω → ℝ) (hX : StronglyAdapted ℱ X) :
    StronglyAdapted (nullAugmentedFiltration ℱ P) X :=
  fun t => (hX t).mono (le_nullAugmentedFiltration ℱ P t)

/-- The actual natural-input Brownian increment contract lifts to the P-null
augmentation under any Q≪P. Ambient P is complete; Q need not be complete. -/
theorem brownian_increment_indep_nullAugmented_natural {Ω C : Type*}
    {mΩ : MeasurableSpace Ω} [TopologicalSpace C]
    [TopologicalSpace.MetrizableSpace C] [MeasurableSpace C] [BorelSpace C]
    (P Q : Measure Ω) [P.IsComplete] [IsProbabilityMeasure Q]
    (hac : Q ≪ P) (B : ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Ω → C)
    (hm : ∀ t, StronglyMeasurable (fun ω => (B t ω, Y t ω)))
    (hBm : Measurable (fun ω t => B t ω)) (hB : IsBrownianReal B Q)
    (hYm : Measurable (fun ω t => Y t ω))
    (hind : IndepFun (fun ω t => B t ω) (fun ω t => Y t ω) Q)
    (s t : ℝ≥0) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance)
      (nullAugmentedFiltration (Filtration.natural (fun r ω => (B r ω, Y r ω)) hm) P s) Q :=
  indep_nullAugmentation_of_absolutelyContinuous hac _ _
    (brownian_increment_indep_natural Q B Y hm hBm hB hYm hind s t hst)

end InterlacingDiffusions.Stochastic
