module

public import InterlacingDiffusions.Stochastic.RegulatorAdapted
public import InterlacingDiffusions.Stochastic.CompactInterlacingPrefixOrientations
import Mathlib.Tactic

/-! Separate adaptation of actual scalar and finite-coordinate compact-prefix
pushes, without changing the previously constructed paths or their versions.
The walls in actual global reflection data are frozen after a deterministic
horizon. This does not concern arbitrary post-lifetime push extensions. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology BigOperators
namespace InterlacingDiffusions.Stochastic

/-- Actual individual pushes are adapted whenever the actual reflected path
and its net are adapted and its frozen original walls are adapted. The input
of the retained global reflection data need not separately be adapted here. -/
theorem stronglyAdapted_frozen_reflectedData_regulators
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (l u : Ω → C(ℝ≥0, ℝ)) (T : ℝ≥0) (D : Ω → Reflection.GlobalData)
    (hwall : ∀ ω, (D ω).lower = Reflection.stoppedContinuous (l ω) T ∧
      (D ω).upper = Reflection.stoppedContinuous (u ω) T)
    (hl : Adapted ℱ (fun t ω => l ω t)) (hu : Adapted ℱ (fun t ω => u ω t))
    (hX : StronglyAdapted ℱ (additiveReflectedPath D))
    (hnet : StronglyAdapted ℱ (fun t ω =>
      additiveReflectedLower D ω t - additiveReflectedUpper D ω t)) :
    StronglyAdapted ℱ (fun t ω => additiveReflectedLower D ω t) ∧
    StronglyAdapted ℱ (fun t ω => additiveReflectedUpper D ω t) := by
  have hla : Adapted ℱ (fun t ω => (D ω).lower t) := by
    intro t
    have he : (fun ω => (D ω).lower t) = (fun ω => l ω (min t T)) := by
      funext ω
      rw [(hwall ω).1]
      rfl
    change Measurable[ℱ t] (fun ω => (D ω).lower t)
    rw [he]
    exact hl.measurable_le (min_le_left _ _)
  have hua : Adapted ℱ (fun t ω => (D ω).upper t) := by
    intro t
    have he : (fun ω => (D ω).upper t) = (fun ω => u ω (min t T)) := by
      funext ω
      rw [(hwall ω).2]
      rfl
    change Measurable[ℱ t] (fun ω => (D ω).upper t)
    rw [he]
    exact hu.measurable_le (min_le_left _ _)
  exact stronglyAdapted_twoWall_regulators ℱ (fun ω => (D ω).input)
    (fun ω => (D ω).lower) (fun ω => (D ω).upper)
    (fun ω => Reflection.globalSolution (D ω)) (fun ω => (D ω).property.1)
    hla hua hX.adapted hnet.adapted

section Unequal
variable {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] {d : CompactUnequalInput n Ω}
  {B : Fin (n + 1) → ℝ≥0 → Ω → ℝ} {hB : ∀ i, ProbabilityTheory.IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    ProbabilityTheory.Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ}

/-- The previously constructed actual unequal-size pushes are separately
adapted; no path, regulator, or null-set version is replaced. -/
theorem CompactUnequalPrefixResult.individual_regulators_adapted
    (S : CompactUnequalPrefixResult P d B hB ℱ hBa hind σ b)
    (hY : ∀ j, Adapted ℱ (fun t ω => d.Y j ω t)) :
    ∀ i, StronglyAdapted ℱ (fun t ω => (S.equation i).lowerPush ω t) ∧
      StronglyAdapted ℱ (fun t ω => (S.equation i).upperPush ω t) := by
  intro i
  have hX : StronglyAdapted ℱ (additiveReflectedPath (S.data i)) := by
    rw [← S.path_eq i]
    exact (S.equation i).adapted
  have hnet : StronglyAdapted ℱ (fun t ω =>
      additiveReflectedLower (S.data i) ω t - additiveReflectedUpper (S.data i) ω t) := by
    rw [← S.lower_eq i, ← S.upper_eq i]
    exact (S.equation i).regulator_adapted
  rw [S.lower_eq i, S.upper_eq i]
  exact stronglyAdapted_frozen_reflectedData_regulators ℱ (d.lower i) (d.upper i)
    d.horizon (S.data i) (S.walls i) (d.walls_adapted ℱ hY i).1
    (d.walls_adapted ℱ hY i).2 hX hnet

end Unequal

section Family
variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ι → ℝ≥0 → Ω → ℝ} {hB : ∀ i, ProbabilityTheory.IsBrownianReal (B i) P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t →
    ProbabilityTheory.Indep (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {a c : ℝ} {T : ℝ≥0}
  {l u : ι → Ω → C(ℝ≥0, ℝ)} {ξ : ι → Ω → ℝ}

/-- This applies in particular to the actual equal and greater-Y families.
Every coordinate's original walls need only be adapted, as in their constructors. -/
theorem CompactCoordinatePrefixFamily.individual_regulators_adapted
    (S : CompactCoordinatePrefixFamily P B hB ℱ hBa hind σ b a c T l u ξ)
    (hl : ∀ i, Adapted ℱ (fun t ω => l i ω t))
    (hu : ∀ i, Adapted ℱ (fun t ω => u i ω t)) :
    ∀ i, StronglyAdapted ℱ (fun t ω => (S.equation i).lowerPush ω t) ∧
      StronglyAdapted ℱ (fun t ω => (S.equation i).upperPush ω t) := by
  intro i
  have hX : StronglyAdapted ℱ (additiveReflectedPath (S.data i)) := by
    rw [← S.path_eq i]
    exact (S.equation i).adapted
  have hnet : StronglyAdapted ℱ (fun t ω =>
      additiveReflectedLower (S.data i) ω t - additiveReflectedUpper (S.data i) ω t) := by
    rw [← S.lower_eq i, ← S.upper_eq i]
    exact (S.equation i).regulator_adapted
  rw [S.lower_eq i, S.upper_eq i]
  exact stronglyAdapted_frozen_reflectedData_regulators ℱ (l i) (u i)
    T (S.data i) (S.walls i) (hl i) (hu i) hX hnet

/-- Both actual finite push arrays are adapted to the same original filtration. -/
theorem CompactCoordinatePrefixFamily.individual_regulator_arrays_adapted
    (S : CompactCoordinatePrefixFamily P B hB ℱ hBa hind σ b a c T l u ξ)
    (hl : ∀ i, Adapted ℱ (fun t ω => l i ω t))
    (hu : ∀ i, Adapted ℱ (fun t ω => u i ω t)) :
    StronglyAdapted ℱ (fun t ω i => (S.equation i).lowerPush ω t) ∧
      StronglyAdapted ℱ (fun t ω i => (S.equation i).upperPush ω t) := by
  have h := S.individual_regulators_adapted hl hu
  constructor
  · intro t
    let : MeasurableSpace Ω := ℱ t
    exact (Measurable.of_eval fun i => ((h i).1 t).measurable).stronglyMeasurable
  · intro t
    let : MeasurableSpace Ω := ℱ t
    exact (Measurable.of_eval fun i => ((h i).2 t).measurable).stronglyMeasurable

end Family
end InterlacingDiffusions.Stochastic
