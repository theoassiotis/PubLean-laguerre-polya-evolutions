module

public import InterlacingDiffusions.Stochastic.OneWallGlobalExistenceData
import Mathlib.Tactic

/-! Actual global one-upper-wall solution carrier, with the increasing push
subtracted in the state equation. Local contact certificates use the unchanged
actual increasing Stieltjes regulator. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

structure OneUpperWallGlobalSolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (σ b : ℝ → ℝ) (ξ : Ω → ℝ) (u : Ω → C(ℝ≥0, ℝ)) where
  path : ℝ≥0 → Ω → ℝ
  push : ℝ≥0 → Ω → ℝ
  adapted : StronglyAdapted ℱ path
  push_adapted : StronglyAdapted ℱ push
  initial : ∀ ω, path 0 ω = ξ ω
  push_zero : ∀ ω, push 0 ω = 0
  continuous_path : ∀ᵐ ω ∂P, Continuous (fun t => path t ω)
  continuous_push : ∀ᵐ ω ∂P, Continuous (fun t => push t ω)
  monotone_push : ∀ᵐ ω ∂P, Monotone (fun t => push t ω)
  wall_bound : ∀ᵐ ω ∂P, ∀ t, path t ω ≤ u ω t
  local_regulator : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
    ∃ k : StieltjesFunction ℝ≥0,
      Continuous k ∧ k 0 = 0 ∧ (∀ t, t ≤ T → k t = push t ω) ∧
      ∀ᵐ t ∂k.measure.restrict (Iic T), path t ω = u ω t
  noise_adapted : StronglyAdapted ℱ (fun t ω => σ (path t ω))
  noise_continuous : ∀ᵐ ω ∂P, Continuous (fun t => σ (path t ω))
  drift_integrable : ∀ᵐ ω ∂P, ∀ s t,
    IntervalIntegrable (fun r : ℝ => b (path r.toNNReal ω)) volume s t
  integral_equation : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
    path T ω - ξ ω - (∫ r in Ioc (0 : ℝ) (T : ℝ), b (path r.toNNReal ω)) + push T ω =
      continuousLocalIto hB ℱ hBa hind (fun t ω => σ (path t ω))
        noise_adapted noise_continuous T ω

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {ξ : Ω → ℝ} {u : Ω → C(ℝ≥0, ℝ)}

/-- The actual upper regulator has finite variation on every finite horizon. -/
theorem OneUpperWallGlobalSolution.finite_variation_push
    (S : OneUpperWallGlobalSolution P B hB ℱ hBa hind σ b ξ u) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, BoundedVariationOn (fun t => S.push t ω) (Iic T) := by
  filter_upwards [S.monotone_push] with ω hm T
  exact boundedVariationOn_Iic_of_monotoneOn _ T (hm.monotoneOn _)

/-- The increasing upper push is nonnegative at every time on one full event. -/
theorem OneUpperWallGlobalSolution.push_nonneg
    (S : OneUpperWallGlobalSolution P B hB ℱ hBa hind σ b ξ u) :
    ∀ᵐ ω ∂P, ∀ t, 0 ≤ S.push t ω := by
  filter_upwards [S.monotone_push] with ω hm t
  rw [← S.push_zero ω]
  exact hm bot_le

end InterlacingDiffusions.Stochastic
