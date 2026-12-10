module

public import InterlacingDiffusions.Stochastic.OneWallExistenceFamilyGeometry
public import InterlacingDiffusions.Stochastic.ReflectedYWLifetimePrefix
import Mathlib.Tactic

/-! Package genuine zero-upper-push reflected prefixes as one-lower-wall
canonical SDE data. The producer separately proves the zero-push premise from
actual artificial first-contact geometry. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {l u : Ω → C(ℝ≥0, ℝ)} {cutoff : Ω → ℝ≥0}

def ReflectedPrefixEquation.toOneLowerWall
    (S : ReflectedPrefixEquation P B hB ℱ hBa hind σ b l u cutoff)
    (hLa : StronglyAdapted ℱ (fun t ω => S.lowerPush ω t))
    (hU : ∀ᵐ ω ∂P, ∀ t, t ≤ cutoff ω → S.upperPush ω t = 0) :
    OneWallPrefixEquation P B hB ℱ hBa hind σ b true l cutoff where
  path := S.path
  noise := S.noise
  drift := S.drift
  push := S.lowerPush
  adapted := S.adapted
  continuous_path := S.continuous_path
  continuous_push := S.continuous_lower
  push_zero := S.lower_zero
  push_adapted := hLa
  wall_bound := by simpa only [Bool.true_eq, ite_true] using S.lower_bound
  contact := S.lower_contact
  noise_adapted := S.noise_adapted
  noise_continuous := S.noise_continuous
  drift_adapted := S.drift_adapted
  drift_continuous := S.drift_continuous
  drift_integrable := S.drift_integrable
  noise_prefix := S.noise_prefix
  drift_prefix := S.drift_prefix
  integral_equation := by
    filter_upwards [S.integral_equation, hU] with ω he hu t ht
    simpa only [Bool.true_eq, ite_true, hu t ht, sub_zero] using he t ht

end InterlacingDiffusions.Stochastic
