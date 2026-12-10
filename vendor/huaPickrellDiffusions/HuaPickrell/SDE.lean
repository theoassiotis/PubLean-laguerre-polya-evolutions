module

public import HuaPickrell.Definitions
public import LaguerreEvolution.Internal.ContinuousLocalItoObject

/-! Strong solutions on given Brownian bases, using the upstream continuous local Itô integral. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace HuaPickrell

universe u

structure BrownianBasis (n : ℕ) (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) where
  filtration : Filtration Time ‹MeasurableSpace Ω›
  B : Fin n → Time → Ω → ℝ
  brownian : ∀ i, IsBrownianReal (B i) μ
  adapted : ∀ i, StronglyAdapted filtration (B i)
  independentPaths : iIndepFun (fun i ω t => B i t ω) μ
  incrementIndependent : ∀ u v : Time, u ≤ v →
    Indep (MeasurableSpace.comap (fun ω i => B i v ω - B i u ω) inferInstance)
      (filtration u) μ
  coordinateIncrementIndependent : ∀ i, ∀ u v : Time, u ≤ v →
    Indep (MeasurableSpace.comap (fun ω => B i v ω - B i u ω) inferInstance)
      (filtration u) μ

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A global continuous adapted trajectory solving the coordinate-wise integral equations.
The last field uses the coordinate's own diffusion coefficient, with localization built into
the integral. The drift is pathwise integrable starting at time zero. -/
structure IsItôTrajectory {E : Type*} [TopologicalSpace E] (D : BrownianBasis n Ω μ)
    (coord diffusion driftTerm : Fin n → E → ℝ) (x : E) (X : Time → Ω → E) : Prop where
  initial : X 0 =ᵐ[μ] fun _ => x
  adapted : StronglyAdapted D.filtration X
  continuous : ∀ᵐ ω ∂μ, Continuous (fun t => X t ω)
  integrandAdapted : ∀ i, StronglyAdapted D.filtration (fun t ω => diffusion i (X t ω))
  integrandContinuous : ∀ i, ∀ᵐ ω ∂μ, Continuous (fun t => diffusion i (X t ω))
  driftIntegrable : ∀ᵐ ω ∂μ, ∀ t i, IntervalIntegrable
    (fun r : ℝ => driftTerm i (X r.toNNReal ω)) volume 0 (t : ℝ)
  equation : ∀ᵐ ω ∂μ, ∀ t i, coord i (X t ω) = coord i x +
    LaguerreGeneral.Internal.continuousLocalIto (D.brownian i) D.filtration (D.adapted i)
      (D.coordinateIncrementIndependent i) (fun u ϖ => diffusion i (X u ϖ))
      (integrandAdapted i) (integrandContinuous i) t ω +
    ∫ r in Ioc (0 : ℝ) (t : ℝ), driftTerm i (X r.toNNReal ω)

def IsHPSolution (s : ℂ) (D : BrownianBasis n Ω μ) (x : Chamber n)
    (X : Time → Ω → Chamber n) : Prop :=
  IsItôTrajectory D (fun i y => y.val i) (fun i y => sigma (y.val i))
    (particleDrift s n) x X ∧
  ∀ᵐ ω ∂μ, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Strict (X r.toNNReal ω)

def IsScalarSolution (b : ℝ → ℝ) (D : BrownianBasis 1 Ω μ)
    (x : ℝ) (X : Time → Ω → ℝ) : Prop :=
  IsItôTrajectory D (fun _ z => z) (fun _ z => sigma z) (fun _ z => b z) x X

/-- Transition law tested on every past event, including the fixed-time marginal at zero. -/
def HasTransitionLaw {E : Type*} [MeasurableSpace E] (D : BrownianBasis n Ω μ)
    (P : MarkovSemigroup E) (X : Time → Ω → E) : Prop :=
  ∀ (u v : Time) (A : Set Ω) (_ : MeasurableSet[D.filtration u] A)
    (U : Set E) (_ : MeasurableSet U),
    ((μ.restrict A).map (X (u + v))) U =
      ∫⁻ ω, P.kernel v (X u ω) U ∂μ.restrict A

/-- A solution which instantly enters the open chamber and is pathwise unique. -/
def IsStrongHPPath (s : ℂ) (D : BrownianBasis n Ω μ) (x : Chamber n)
    (X : Time → Ω → Chamber n) : Prop :=
  IsHPSolution s D x X ∧
    (∀ᵐ ω ∂μ, ∀ t : Time, 0 < t → Strict (X t ω)) ∧
    (∀ Y : Time → Ω → Chamber n, IsHPSolution s D x Y → ∀ᵐ ω ∂μ, ∀ t, X t ω = Y t ω)

/-- For the final realization theorems, the probability-space universe is arbitrary. -/
def RealizesHPSDE (s : ℂ) (n : ℕ) (P : MarkovSemigroup (Chamber n)) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D : BrownianBasis n Ω μ) (x : Chamber n),
    ∃ X : Time → Ω → Chamber n, IsStrongHPPath s D x X ∧ HasTransitionLaw D P X

/-- A scalar diffusion and an actual Lebesgue density of its transition kernel.
The definition applies to the primal and dual drifts. -/
def IsScalarDiffusion (b : ℝ → ℝ) (P : MarkovSemigroup ℝ) (p : TransitionDensity) : Prop :=
  (∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D : BrownianBasis 1 Ω μ) (x : ℝ),
    ∃ X : Time → Ω → ℝ, IsScalarSolution b D x X ∧
      (∀ Y : Time → Ω → ℝ, IsScalarSolution b D x Y → ∀ᵐ ω ∂μ, ∀ t, X t ω = Y t ω) ∧
      HasTransitionLaw D P X) ∧
  (∀ t : Time, 0 < t → Continuous fun z : ℝ × ℝ => p t z.1 z.2) ∧
  ∀ t : Time, 0 < t → ∀ x : ℝ,
    (∀ y, 0 ≤ p t x y) ∧ P.kernel t x = volume.withDensity (fun y => ENNReal.ofReal (p t x y))

end HuaPickrell
