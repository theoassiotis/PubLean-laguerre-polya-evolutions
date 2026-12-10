module

public import InterlacingDiffusions.Stochastic.ScalarItoFiniteVariationContinuous
public import InterlacingDiffusions.Reflection.RegulatorSign
public import LaguerreEvolution.Internal.BoundedProcessExpectation
public import LaguerreEvolution.Internal.IntegralGronwallBound
import Mathlib.Tactic

/-! Bounded actual reflected scalar solution data for the Yamada--Watanabe
comparison. Source: Assiotis--O'Connell--Warren, arXiv:1607.07182v3,
Appendix 5.1, equation (59) and Proposition 5.2. The bounds below are an
explicit intermediate restriction; no localization or existence is asserted. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- An analytic YW test family. Its construction from a general modulus is a
separate obligation. The curvature condition is stated for the actual noise
coefficient, so that the factor 2 in sigma = sqrt(2a) cannot be suppressed. -/
structure YWTestFamilyOn (σ : ℝ → ℝ) (D : Set ℝ) where
  test : ℕ → ℝ → ℝ
  smooth : ∀ n, ContDiff ℝ 2 (test n)
  zero : ∀ n, test n 0 = 0
  slope_bound : ∀ n x, |deriv (test n) x| ≤ 1
  slope_neg : ∀ n x, x ≤ 0 → deriv (test n) x ≤ 0
  slope_pos : ∀ n x, 0 ≤ x → 0 ≤ deriv (test n) x
  curvature_bound : ℕ → ℝ≥0
  curvature_norm : ∀ n x, ‖iteratedDeriv 2 (test n) x‖ ≤ (curvature_bound n : ℝ)
  error : ℕ → ℝ≥0
  error_tendsto : Tendsto (fun n => (error n : ℝ)) atTop (𝓝 0)
  approximate : ∀ n x, |x| - (error n : ℝ) ≤ test n x ∧ test n x ≤ |x|
  correction : ℕ → ℝ≥0
  correction_tendsto : Tendsto (fun n => (correction n : ℝ)) atTop (𝓝 0)
  curvature_noise : ∀ n x, x ∈ D → ∀ y, y ∈ D →
    (1 / 2 : ℝ) * iteratedDeriv 2 (test n) (x - y) * (σ x - σ y) ^ 2 ≤
      (correction n : ℝ)

/-- The global-domain specialization, retained for the bounded comparison. -/
abbrev YWTestFamily (σ : ℝ → ℝ) := YWTestFamilyOn σ univ

/-- Two instances with the same parameters are genuine solutions with the same
Brownian driver and moving walls. The canonical integral equation, continuity,
actual Stieltjes contact measures and adaptation are stored, never an expected
absolute-difference estimate. Deterministic path/noise bounds restrict this to
the bounded intermediate comparison theorem. -/
structure BoundedReflectedSolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (σ b : ℝ → ℝ) (lower upper : Ω → C(ℝ≥0, ℝ)) where
  path : ℝ≥0 → Ω → ℝ
  lowerPush : Ω → StieltjesFunction ℝ≥0
  upperPush : Ω → StieltjesFunction ℝ≥0
  adapted : StronglyAdapted ℱ path
  continuous_path : ∀ᵐ ω ∂P, Continuous (fun t => path t ω)
  continuous_lower : ∀ᵐ ω ∂P, Continuous (lowerPush ω)
  continuous_upper : ∀ᵐ ω ∂P, Continuous (upperPush ω)
  lower_zero : ∀ᵐ ω ∂P, lowerPush ω 0 = 0
  upper_zero : ∀ᵐ ω ∂P, upperPush ω 0 = 0
  regulator_adapted : StronglyAdapted ℱ (fun t ω => lowerPush ω t - upperPush ω t)
  lower_bound : ∀ᵐ ω ∂P, ∀ t, lower ω t ≤ path t ω
  upper_bound : ∀ᵐ ω ∂P, ∀ t, path t ω ≤ upper ω t
  lower_contact : ∀ᵐ ω ∂P, (lowerPush ω).measure {t | lower ω t < path t ω} = 0
  upper_contact : ∀ᵐ ω ∂P, (upperPush ω).measure {t | path t ω < upper ω t} = 0
  pathBound : ℝ≥0
  path_bounded : ∀ᵐ ω ∂P, ∀ t, ‖path t ω‖ ≤ (pathBound : ℝ)
  noiseBound : ℝ≥0
  noise_bounded : ∀ᵐ ω ∂P, ∀ t, ‖σ (path t ω)‖ ≤ (noiseBound : ℝ)
  drift_integrable : ∀ᵐ ω ∂P, ∀ s t,
    IntervalIntegrable (fun r : ℝ => b (path r.toNNReal ω)) volume s t
  integral_equation : ∀ T, ∃ H : predictableL2Closure ℱ P,
    (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
      horizonIntegrand (fun t ω => σ (path t ω)) T ∧
        (fun ω => path T ω - path 0 ω -
          (∫ r in Ioc (0 : ℝ) (T : ℝ), b (path r.toNNReal ω)) -
          (lowerPush ω T - upperPush ω T)) =ᵐ[P]
            itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H

end InterlacingDiffusions.Stochastic
