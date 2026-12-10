module

public import InterlacingDiffusions.Stochastic.ReflectedYWOpenIntervalClocks
import Mathlib.Tactic

/-! Actual locally reflected stochastic solutions before first wall touch or physical exit.
The local regulators are specified by actual compatible finite Stieltjes
prefixes; no individual regulator value or finite variation is asserted at
or beyond the first touch. Clock exhaustion is proved outside this carrier. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

structure ReflectedYWOpenIntervalSolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (σ b : ℝ → ℝ) (a c : ℝ) (η : ℝ≥0) (ξ : Ω → ℝ) (l u : Ω → C(ℝ≥0, ℝ)) where
  path : ℝ≥0 → Ω → ℝ
  lowerPush : ℝ≥0 → Ω → ℝ
  upperPush : ℝ≥0 → Ω → ℝ
  adapted : StronglyAdapted ℱ path
  net_adapted : StronglyAdapted ℱ (fun t ω => lowerPush t ω - upperPush t ω)
  initial : ∀ ω, path 0 ω = ξ ω
  lower_zero : ∀ ω, lowerPush 0 ω = 0
  upper_zero : ∀ ω, upperPush 0 ω = 0
  prefix_data : ∀ n, ReflectedPrefixEquation P B hB ℱ hBa hind σ b l u
    (openIntervalWallClock l u a c η n)
  path_agreement : ∀ n, ∀ᵐ ω ∂P, ∀ t, t ≤ openIntervalWallClock l u a c η n ω →
    (prefix_data n).path t ω = path t ω
  lower_agreement : ∀ n, ∀ᵐ ω ∂P, ∀ t, t ≤ openIntervalWallClock l u a c η n ω →
    (prefix_data n).lowerPush ω t = lowerPush t ω
  upper_agreement : ∀ n, ∀ᵐ ω ∂P, ∀ t, t ≤ openIntervalWallClock l u a c η n ω →
    (prefix_data n).upperPush ω t = upperPush t ω

end InterlacingDiffusions.Stochastic
