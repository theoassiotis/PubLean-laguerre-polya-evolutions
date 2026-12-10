module

public import InterlacingDiffusions.Analysis.ScalarRegularEndpointLimits
public import InterlacingDiffusions.Stochastic.CompactScalarOneWallExistence

/-! Original-coefficient local reflected continuation at a finite regular end
of the source diffusion, through the first hit of an artificial interior
cutoff. -/

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic

/-- Same-basis scalar continuation for `L = a ∂² + b ∂` at a finite regular
reflecting endpoint. The selected endpoint carries the source (BC+)
coefficient limits. The original interior (R) and (YW) data provide the
original drift and √(2a) noise throughout the closed compact prefix. -/
theorem exists_compactScalarOneWallSolution_of_bcPlus
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    (isLower : Bool) (l u : ℝ) (hlu : l < u)
    (D : ScalarRegularEndpointLimits a b I (if isLower then l else u))
    (hdom : Icc l u \ {if isLower then l else u} ⊆ I)
    (L : ℝ≥0) (hb : LipschitzOnWith L b I)
    {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
    (hnoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
      (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)
    (ξ : Ω → ℝ) (hξa : StronglyMeasurable[ℱ 0] ξ) (hξ : ∀ ω, ξ ω ∈ Icc l u) :
    Nonempty (CompactScalarOneWallSolution P B hB ℱ hBa hind
      (fun z => Real.sqrt (2 * a z)) b isLower l u ξ) := by
  obtain ⟨hb', hσ, hnoise'⟩ := D.compact_coefficients R isLower hlu hdom L hb hρ hnoise
  exact exists_compactScalarOneWallSolution hB ℱ hBa hind hnull b _ isLower l u hlu.le L
    hb' hσ hρ 2 hnoise' ξ hξa hξ

end InterlacingDiffusions.Stochastic
