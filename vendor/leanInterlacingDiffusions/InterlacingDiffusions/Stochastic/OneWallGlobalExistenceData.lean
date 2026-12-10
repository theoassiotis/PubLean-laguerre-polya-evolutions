module

public import InterlacingDiffusions.Stochastic.OneWallExistenceFamilyData
public import InterlacingDiffusions.Stochastic.OneWallClockExhaustionPatch
import Mathlib.Tactic

/-! Actual global one-lower-wall solution carrier. Its regulator is an adapted
real process, continuous and increasing on one full event, with genuine local
Stieltjes certificates at every finite horizon. No Stieltjes modification on
exceptional samples is assumed. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

structure OneLowerWallGlobalSolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (σ b : ℝ → ℝ) (ξ : Ω → ℝ) (l : Ω → C(ℝ≥0, ℝ)) where
  path : ℝ≥0 → Ω → ℝ
  push : ℝ≥0 → Ω → ℝ
  adapted : StronglyAdapted ℱ path
  push_adapted : StronglyAdapted ℱ push
  initial : ∀ ω, path 0 ω = ξ ω
  push_zero : ∀ ω, push 0 ω = 0
  continuous_path : ∀ᵐ ω ∂P, Continuous (fun t => path t ω)
  continuous_push : ∀ᵐ ω ∂P, Continuous (fun t => push t ω)
  monotone_push : ∀ᵐ ω ∂P, Monotone (fun t => push t ω)
  wall_bound : ∀ᵐ ω ∂P, ∀ t, l ω t ≤ path t ω
  local_regulator : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
    ∃ k : StieltjesFunction ℝ≥0,
      Continuous k ∧ k 0 = 0 ∧ (∀ t, t ≤ T → k t = push t ω) ∧
      ∀ᵐ t ∂k.measure.restrict (Iic T), path t ω = l ω t
  noise_adapted : StronglyAdapted ℱ (fun t ω => σ (path t ω))
  noise_continuous : ∀ᵐ ω ∂P, Continuous (fun t => σ (path t ω))
  drift_integrable : ∀ᵐ ω ∂P, ∀ s t,
    IntervalIntegrable (fun r : ℝ => b (path r.toNNReal ω)) volume s t
  integral_equation : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
    path T ω - ξ ω - (∫ r in Ioc (0 : ℝ) (T : ℝ), b (path r.toNNReal ω)) - push T ω =
      continuousLocalIto hB ℱ hBa hind (fun t ω => σ (path t ω))
        noise_adapted noise_continuous T ω

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {ξ : Ω → ℝ} {l : Ω → C(ℝ≥0, ℝ)}

/-- The actual globally increasing regulator has finite variation on every
finite horizon, with no moment bound on the supplied wall. -/
theorem OneLowerWallGlobalSolution.finite_variation_push
    (S : OneLowerWallGlobalSolution P B hB ℱ hBa hind σ b ξ l) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, BoundedVariationOn (fun t => S.push t ω) (Iic T) := by
  filter_upwards [S.monotone_push] with ω hm T
  exact boundedVariationOn_Iic_of_monotoneOn _ T (hm.monotoneOn _)

/-- Zero initial value and actual monotonicity make the regulator nonnegative
at every time on the same full event. -/
theorem OneLowerWallGlobalSolution.push_nonneg
    (S : OneLowerWallGlobalSolution P B hB ℱ hBa hind σ b ξ l) :
    ∀ᵐ ω ∂P, ∀ t, 0 ≤ S.push t ω := by
  filter_upwards [S.monotone_push] with ω hm t
  rw [← S.push_zero ω]
  exact hm bot_le

end InterlacingDiffusions.Stochastic
