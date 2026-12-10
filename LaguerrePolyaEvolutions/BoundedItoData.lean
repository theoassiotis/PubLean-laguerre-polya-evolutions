module

public import LaguerrePolyaEvolutions.MartingaleMeshTests
public import LaguerreEvolution.Internal.FiniteVectorTaylor

/-! Bounded stopped data for the finite-dimensional Itô calculation in
Assiotis–Li, (43)–(46). The covariance is the density from compensated
products on the given filtration. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace LaguerrePolyaEvolutions

open GLNSpde.Draft

def primitive {Ω : Type} (a : Process Ω ℝ) (t : Time) (ω : Ω) : ℝ :=
  timeIntegral (fun u => a u ω) t

def coordinateResidual {Ω ι : Type} (X : Process Ω (ι → ℝ))
    (a : ι → Process Ω ℝ) (i : ι) (t : Time) (ω : Ω) : ℝ :=
  X t ω i - X 0 ω i - primitive (a i) t ω

structure BoundedItoData {Ω ι : Type} [m : MeasurableSpace Ω]
    (P : Measure Ω) (F : Filtration Time m) (X : Process Ω (ι → ℝ))
    (a : ι → Process Ω ℝ) (q : ι → ι → Process Ω ℝ) (K : Set (ι → ℝ)) : Prop where
  state_adapted : StronglyAdapted F X
  state_continuous : ∀ ω, Continuous (fun t => X t ω)
  state_mem : ∀ t ω, X t ω ∈ K
  drift_progressive : ∀ i, IsStronglyProgressive F (a i)
  covariance_progressive : ∀ i j, IsStronglyProgressive F (q i j)
  drift_bounded : ∃ C : ℝ, ∀ i t ω, ‖a i t ω‖ ≤ C
  covariance_bounded : ∃ C : ℝ, ∀ i j t ω, ‖q i j t ω‖ ≤ C
  martingale_bounded : ∃ C : ℝ, ∀ i t ω, ‖coordinateResidual X a i t ω‖ ≤ C
  bracket_bounded : ∃ C : ℝ, ∀ i j t ω, ‖primitive (q i j) t ω‖ ≤ C
  martingale : ∀ i, Martingale (coordinateResidual X a i) F P
  compensated : ∀ i j, Martingale (fun t =>
    coordinateResidual X a i t * coordinateResidual X a j t - primitive (q i j) t) F P

def itoFirstOrder {ι : Type} [DecidableEq ι] (f : (ι → ℝ) → ℝ)
    [Fintype ι] (x : ι → ℝ) (i : ι) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

def itoSecondOrder {ι : Type} [DecidableEq ι] (f : (ι → ℝ) → ℝ)
    [Fintype ι] (x : ι → ℝ) (i j : ι) : ℝ :=
  fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1)

def itoGenerator {ι : Type} [Fintype ι] [DecidableEq ι] (f : (ι → ℝ) → ℝ)
    (x a : ι → ℝ) (q : ι → ι → ℝ) : ℝ :=
  (∑ i, itoFirstOrder f x i * a i) + (1 / 2 : ℝ) * ∑ i, ∑ j, itoSecondOrder f x i j * q i j

end LaguerrePolyaEvolutions
