module

public import InterlacingDiffusions.Stochastic.YamadaWatanabeLifetimeClockAdapters
public import InterlacingDiffusions.Stochastic.YamadaWatanabeOneWall
public import InterlacingDiffusions.Stochastic.OneWallGrowthPrefix
import Mathlib.Tactic

/-! Literal artificial-wall clocks and actual bounded one-wall prefix-family
carrier. Consistency and exhaustion are not fields of this carrier. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- Auxiliary unit gap used only to control the original wall norm. -/
def oneWallAuxUpper {Ω : Type*} (l : Ω → C(ℝ≥0, ℝ)) : Ω → C(ℝ≥0, ℝ) :=
  fun ω => l ω + ContinuousMap.const ℝ≥0 1

def oneWallNormCap (M : ℝ≥0) (n : ℕ) : ℝ≥0 := (2 * M + 1) + n + 1

def oneWallArtificialUpper (M : ℝ≥0) (n : ℕ) : ℝ≥0 :=
  (oneWallNormCap M n + M + 2) * 2^n

def oneWallWallClock {Ω : Type*} (l : Ω → C(ℝ≥0, ℝ)) (M : ℝ≥0) (n : ℕ) : Ω → ℝ≥0 :=
  ywLifetimeClock l (oneWallAuxUpper l) (2 * M + 1) n

/-- True first upper contact, capped at the construction horizon. -/
def oneWallUpperHitClock {Ω : Type*} (D : ℕ → Ω → Reflection.GlobalData)
    (M : ℝ≥0) (n : ℕ) : Ω → ℝ≥0 :=
  boundedClosedExitTime
    (fun t ω => (oneWallArtificialUpper M n : ℝ) - additiveReflectedPath (D n) t ω) (n+1)

def oneWallExistenceClock {Ω : Type*} (D : ℕ → Ω → Reflection.GlobalData)
    (l : Ω → C(ℝ≥0, ℝ)) (M : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ≥0 :=
  min (oneWallWallClock l M n ω) (oneWallUpperHitClock D M n ω)

/-- Actual artificial-two-wall constructions together with their genuine
one-wall equations before first artificial contact and wall-norm exit. -/
structure OneWallExistenceFamily {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (σ b : ℝ → ℝ) (M : ℝ≥0) (ξ : Ω → ℝ) (l : Ω → C(ℝ≥0, ℝ)) where
  data : ℕ → Ω → Reflection.GlobalData
  integral : ℕ → ℝ≥0 → Ω → ℝ
  walls : ∀ (n : ℕ) ω,
    (data n ω).lower = Reflection.stoppedContinuous (l ω) (oneWallWallClock l M n ω) ∧
    (data n ω).upper = ContinuousMap.const ℝ≥0 (oneWallArtificialUpper M n : ℝ)
  path_adapted : ∀ (n : ℕ), StronglyAdapted ℱ (additiveReflectedPath (data n))
  net_adapted : ∀ (n : ℕ), StronglyAdapted ℱ (fun t ω =>
    additiveReflectedLower (data n) ω t - additiveReflectedUpper (data n) ω t)
  initial : ∀ (n : ℕ) ω, additiveReflectedPath (data n) 0 ω = ξ ω
  integral_adapted : ∀ (n : ℕ), StronglyAdapted ℱ (integral n)
  integral_martingale : ∀ (n : ℕ), Martingale (integral n) ℱ P
  integral_continuous : ∀ (n : ℕ), ∀ᵐ ω ∂P, Continuous (fun t => integral n t ω)
  integral_memLp : ∀ (n : ℕ) t, MemLp (integral n t) 2 P
  equation : ∀ (n : ℕ), ∀ᵐ ω ∂P, ∀ t, t ≤ (n+1 : ℝ≥0) →
    additiveReflectedPath (data n) t ω = ξ ω +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), b (additiveReflectedPath (data n) r.toNNReal ω)) +
      integral n t ω + additiveReflectedLower (data n) ω t - additiveReflectedUpper (data n) ω t
  terminal : ∀ (n : ℕ) t, t ≤ (n+1 : ℝ≥0) → ∃ H : predictableL2Closure ℱ P,
    (H.val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
      horizonIntegrand (fun s ω => σ (additiveReflectedPath (data n) s ω)) t ∧
    integral n t =ᵐ[P] itoTerminalIsometry hB.toIsPreBrownianReal ℱ hBa hind H
  prefix_data : ∀ (n : ℕ), OneWallPrefixEquation P B hB ℱ hBa hind σ b true l
    (oneWallExistenceClock data l M n)
  prefix_path : ∀ (n : ℕ), (prefix_data n).path = additiveReflectedPath (data n)
  prefix_push : ∀ (n : ℕ), (prefix_data n).push = additiveReflectedLower (data n)

end InterlacingDiffusions.Stochastic
