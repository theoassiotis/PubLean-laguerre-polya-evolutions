module

public import InterlacingDiffusions.Stochastic.NullAugmentedFiltration

/-! An actual complete ambient Brownian basis, built by Mathlib measure
completion. Underlying input paths and their laws are unchanged. Output
measurability is on this new completed basis, not silently on the old one. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace InterlacingDiffusions.Stochastic

/-- Regard the original past sigma-algebras as subalgebras of the explicitly
completed ambient probability space. -/
def completionFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)) where
  seq t := ℱ t
  mono' := fun _ _ hst => ℱ.mono hst
  le' t S hS := (ℱ.le t S hS).nullMeasurableSet

/-- The completed ambient measure is an actual probability. -/
theorem completion_probability {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] : IsProbabilityMeasure P.completion := by
  constructor
  change P univ = 1
  exact measure_univ

/-- Original adapted evaluations remain adapted on the completed basis. -/
theorem completionFiltration_stronglyAdapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
    (hBa : StronglyAdapted ℱ B) :
    StronglyAdapted (completionFiltration ℱ P) (fun t (ω : NullMeasurableSpace Ω P) => B t ω) :=
  hBa

/-- Actual Brownian finite-dimensional laws and continuous paths survive
ambient completion, proved from finite evaluation maps and identical measures. -/
theorem completion_isBrownianReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) :
    IsBrownianReal (fun t (ω : NullMeasurableSpace Ω P) => B t ω) P.completion := by
  refine ⟨⟨fun I => ?_⟩, hB.cont⟩
  have hm : Measurable (fun ω => I.restrict (B · ω)) :=
    Measurable.of_eval (fun i => hBm i)
  have hmc : Measurable (fun ω : NullMeasurableSpace Ω P => I.restrict (B · ω)) :=
    hm.mono (fun _ hs => hs.nullMeasurableSet) le_rfl
  refine ⟨hmc.aemeasurable, ?_⟩
  ext S hS
  rw [Measure.map_apply hmc hS, ← (hB.hasLaw I).map_eq, Measure.map_apply hm hS]
  rfl

/-- Original past-increment independence also transfers to completion. -/
theorem completionFiltration_increment_indep {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (s t : ℝ≥0) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap
      (fun ω : NullMeasurableSpace Ω P => B t ω - B s ω) inferInstance)
      (completionFiltration ℱ P s) P.completion := by
  apply (ProbabilityTheory.Indep_iff _ _ _).mpr
  intro S A hS hA
  exact (ProbabilityTheory.Indep_iff _ _ P).mp (hind s t hst) S A hS hA

end InterlacingDiffusions.Stochastic
