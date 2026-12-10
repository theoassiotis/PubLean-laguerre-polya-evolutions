module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelIndependence
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! Deterministic-start laws on the Borel space of continuous paths. -/

@[expose] public section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory
open LaguerreGeneral.Internal
open MatrixBougerol.RelativeNullAugmentation

namespace InterlacingDiffusions.Stochastic.ScalarWeakLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ : ℝ → ℝ} {hσc : Continuous σ} {x : ℝ}

/-- The actual continuous-path-valued random variable of a global solution. -/
def GlobalScalarSolution.continuousPath
    (X : GlobalScalarSolution P B hB ℱ hBa hind σ hσc x) (ω : Ω) :
    ContinuousMap ℝ≥0 ℝ := ⟨fun t => X.path t ω, X.continuous_path ω⟩

@[simp] theorem GlobalScalarSolution.continuousPath_apply
    (X : GlobalScalarSolution P B hB ℱ hBa hind σ hσc x) (ω : Ω) (t : ℝ≥0) :
    X.continuousPath ω t = X.path t ω := rfl

/-- A solution with ambient-measurable time evaluations has a measurable
continuous-path-valued version, with its actual paths at every sample. -/
theorem GlobalScalarSolution.continuousPath_measurable
    (X : GlobalScalarSolution P B hB ℱ hBa hind σ hσc x) : Measurable X.continuousPath :=
  ContinuousMap.measurable_iff_eval.mpr fun t => ((X.adapted t).mono (ℱ.le t)).measurable

end InterlacingDiffusions.Stochastic.ScalarWeakLaw

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

open InterlacingDiffusions.Stochastic.ScalarWeakLaw

/-- Measurability in the relative completion also holds for the actual path
with the Borel compact-open sigma algebra. -/
theorem global_scalar_continuousPath_measurable_brownian_completion
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P}
    {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {σ : ℝ → ℝ} {L C : ℝ≥0} (hσ : LipschitzWith L σ)
    (hσb : ∀ z, ‖σ z‖ ≤ (C : ℝ)) {x : ℝ}
    (X : GlobalScalarSolution P B hB ℱ hBa hind σ hσ.continuous x) :
    Measurable[relativeCompletion P
      (MeasurableSpace.comap (fun ω t => B t ω) inferInstance)] X.continuousPath := by
  let : MeasurableSpace Ω := relativeCompletion P
    (MeasurableSpace.comap (fun ω t => B t ω) inferInstance)
  exact ContinuousMap.measurable_iff_eval.mpr fun _ =>
    (global_scalar_path_measurable_brownian_completion hσ hσb X).eval

/-- Cross-basis deterministic-start transport holds in Borel continuous path
space, through the checked whole-process scalar Picard law. -/
theorem global_scalar_continuousPath_identDistrib
    {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {B : ℝ≥0 → Ω → ℝ} {C : ℝ≥0 → Ω' → ℝ}
    {hB : IsBrownianReal B P} {hC : IsBrownianReal C Q}
    {ℱ : Filtration ℝ≥0 mΩ} {𝒢 : Filtration ℝ≥0 mΩ'}
    {hBa : StronglyAdapted ℱ B} {hCa : StronglyAdapted 𝒢 C}
    {hindB : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {hindC : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => C t ω - C s ω) inferInstance) (𝒢 s) Q}
    {σ : ℝ → ℝ} {L D : ℝ≥0} (hσ : LipschitzWith L σ)
    (hσb : ∀ z, ‖σ z‖ ≤ (D : ℝ)) {x : ℝ}
    (X : GlobalScalarSolution P B hB ℱ hBa hindB σ hσ.continuous x)
    (Y : GlobalScalarSolution Q C hC 𝒢 hCa hindC σ hσ.continuous x) :
    IdentDistrib X.continuousPath Y.continuousPath P Q := by
  let e := MeasurableEquiv.continuousMapToFun ℝ≥0 ℝ
  have hX := X.continuousPath_measurable
  have hY := Y.continuousPath_measurable
  have hlaw := global_scalar_path_identDistrib hB hC ℱ 𝒢 hBa hCa hindB hindC σ L D hσ hσb x X Y
  refine ⟨hX.aemeasurable, hY.aemeasurable, Measure.ext fun A hA => ?_⟩
  obtain ⟨S, hS, hSA⟩ := e.symm.measurable hA
  have hpre (f : ContinuousMap ℝ≥0 ℝ) : f ∈ A ↔ (f : ℝ≥0 → ℝ) ∈ S := by
    have h := congrArg (fun s => e f ∈ s) hSA
    change f ∈ A ↔ (e f).val ∈ S
    exact Iff.of_eq (by simpa only [mem_preimage, e.symm_apply_apply] using h.symm)
  rw [Measure.map_apply hX hA, Measure.map_apply hY hA]
  change P {ω | X.continuousPath ω ∈ A} = Q {ω | Y.continuousPath ω ∈ A}
  simp_rw [hpre]
  have he := congrArg (fun μ : Measure (ℝ≥0 → ℝ) => μ S) hlaw.map_eq
  rwa [Measure.map_apply_of_aemeasurable hlaw.aemeasurable_fst hS,
    Measure.map_apply_of_aemeasurable hlaw.aemeasurable_snd hS] at he

end InterlacingDiffusions.Stochastic.ScalarStartLaw
