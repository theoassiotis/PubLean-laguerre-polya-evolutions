module

public import HuaPickrell.Statements

 

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory

namespace HuaPickrell

universe u

/-- The stochastic input needed from any replacement for the unsupported application
of Graczyk–Małecki in §4. It contains no Markov kernel or determinant identification. -/
def SingularStartInput : Prop :=
  ∀ (s : ℂ) (n : ℕ), 0 < n →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (D : BrownianBasis n Ω μ) (x : Chamber n),
      ∃ X : Time → Ω → Chamber n, IsStrongHPPath s D x X

def ScalarDiffusionInput : Prop :=
  ∀ (s : ℂ) (n : ℕ), 0 < n →
    (∃ (P : MarkovSemigroup ℝ) (p : TransitionDensity),
      IsScalarDiffusion.{u} (drift s n) P p) ∧
    (∃ (Q : MarkovSemigroup ℝ) (q : TransitionDensity),
      IsScalarDiffusion.{u} (dualDrift s n) Q q)

noncomputable def weightedLinkDensity {n : ℕ} (s : ℂ)
    (x : Chamber (n + 1)) (y : Chamber n) : ℝ := by
  classical
  exact if Interlaces x y then ∏ i : Fin n, dualSpeed s (n + 1) (y.val i) else 0

/-- The density identity in (13) at strict starts and targets. The two scalar densities
refer to the primal and dual diffusion, both at level n + 1. -/
def WeightedIntertwining {n : ℕ} (s : ℂ) (p q : TransitionDensity) : Prop :=
  ∀ (t : Time), 0 < t → ∀ (x : Chamber (n + 1)), Strict x →
    ∀ (z : Chamber n), Strict z →
      (∫⁻ y, ENNReal.ofReal (karlinMcGregor p t x y * weightedLinkDensity s y z)
        ∂chamberVolume (n + 1)) =
      (∫⁻ y, ENNReal.ofReal (weightedLinkDensity s x y * karlinMcGregor q t y z)
        ∂chamberVolume n)

abbrev AdjacentLinks := (k : ℕ) → Kernel (Chamber (k + 2)) (Chamber (k + 1))
abbrev LevelLaws := (k : ℕ) → ProbabilityMeasure (Chamber (k + 1))

def Coherent (K : AdjacentLinks) (ν : LevelLaws) : Prop :=
  ∀ k, (K k) ∘ₘ (ν (k + 1) : Measure (Chamber (k + 2))) =
    (ν k : Measure (Chamber (k + 1)))

def ProjectsTo (links : BoundaryLinks) (μ : ProbabilityMeasure Boundary)
    (ν : LevelLaws) : Prop :=
  ∀ k, (links k) ∘ₘ (μ : Measure Boundary) = (ν k : Measure (Chamber (k + 1)))

/-- Exact boundary data used in the specialization of Borodin–Olshanski Prop. 2.4.
The statement describes the input classification and Feller links. -/
def HasFellerBoundary (K : AdjacentLinks) (links : BoundaryLinks) : Prop :=
  (∀ k, IsMarkovKernel (K k) ∧ MapsC0 (K k)) ∧
  (∀ k, IsMarkovKernel (links k) ∧ MapsC0 (links k)) ∧
  (∀ k, (K k).comp (links (k + 1)) = links k) ∧
  ∀ ν : LevelLaws, Coherent K ν → ∃! μ : ProbabilityMeasure Boundary, ProjectsTo links μ ν

def FiniteCompatible (K : AdjacentLinks) (P : FiniteFamily) : Prop :=
  ∀ k t, (K k).comp ((P (k + 1)).kernel t) = ((P k).kernel t).comp (K k)

/-- The kernel-valued specialization specified by the identified Feller boundary. -/
def BoundaryLiftingInput : Prop :=
  ∀ (K : AdjacentLinks) (links : BoundaryLinks) (P : FiniteFamily),
    HasFellerBoundary K links → FiniteCompatible K P → (∀ k, IsFeller (P k)) →
      ∃! Q : MarkovSemigroup Boundary,
        IsFeller Q ∧ ∀ k t, (links k).comp (Q.kernel t) = ((P k).kernel t).comp (links k)

end HuaPickrell
