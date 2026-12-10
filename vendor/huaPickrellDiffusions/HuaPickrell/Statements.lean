module

public import HuaPickrell.SDE




@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ZeroAtInfty

namespace HuaPickrell

universe u

/-- The finite process is specified by its scalar input, its strict-start determinant
density, and the transition laws of the global SDE at every closed-chamber start. -/
def IsFiniteHPSemigroup (s : ℂ) (n : ℕ) (P : MarkovSemigroup (Chamber n)) : Prop :=
  ∃ (p : TransitionDensity) (S : MarkovSemigroup ℝ),
    IsScalarDiffusion.{u} (drift s n) S p ∧
      HasHPInteriorDensity s p P ∧ RealizesHPSDE.{u} s n P

/-- Lemma 4.2, p. 16 and equation (11). -/
def Lemma42 : Prop :=
  ∀ (s : ℂ) (n : ℕ), 0 < n →
    ∃! P : MarkovSemigroup (Chamber n), IsFiniteHPSemigroup.{u} s n P

/-- Lemma 4.3, pp. 18–21. -/
def Lemma43 : Prop :=
  ∀ (s : ℂ) (n : ℕ), 0 < n → ∀ P : MarkovSemigroup (Chamber n),
    IsFiniteHPSemigroup.{u} s n P → IsFeller P

/-- Proposition 4.4, pp. 21–22. -/
def Proposition44 : Prop :=
  ∀ (s : ℂ) (n : ℕ), 0 < n → -(1 / 2 : ℝ) < s.re →
    ∀ P : MarkovSemigroup (Chamber n), IsFiniteHPSemigroup.{u} s n P →
      ∃ μ : ProbabilityMeasure (Chamber n), IsFiniteHPLaw s n μ ∧ IsUniqueInvariant P μ

/-- Theorem 5.1, p. 24 and equation (14). -/
def Theorem51 : Prop :=
  ∀ (s : ℂ) (n : ℕ), 0 < n →
    ∀ (P : MarkovSemigroup (Chamber n)) (P' : MarkovSemigroup (Chamber (n + 1)))
      (K : Kernel (Chamber (n + 1)) (Chamber n)),
      IsFiniteHPSemigroup.{u} s n P → IsFiniteHPSemigroup.{u} s (n + 1) P' →
      IsSpectralLink K →
      ∀ (t : Time) (f : C₀(Chamber n, ℝ)) (x : Chamber (n + 1)),
        kernelAction (P'.kernel t) (kernelAction K f) x =
          kernelAction K (kernelAction (P.kernel t) f) x

/-- Corollary 5.3, p. 24. Positive levels are indexed by k + 1. -/
def Corollary53 : Prop :=
  ∀ (s : ℂ) (P : FiniteFamily) (links : BoundaryLinks),
    (∀ k, IsFiniteHPSemigroup.{u} s (k + 1) (P k)) →
    (∀ k, IsBoundaryLink (links k)) →
    ∃ Q : MarkovSemigroup Boundary,
      IsFeller Q ∧ BoundaryCompatible links P Q ∧
      (∀ Q' : MarkovSemigroup Boundary,
        IsFeller Q' → BoundaryCompatible links P Q' → Q' = Q) ∧
      (-(1 / 2 : ℝ) < s.re →
        ∃ μ : ProbabilityMeasure Boundary, IsBoundaryHPLaw s links μ ∧ IsUniqueInvariant Q μ)

/-- The identity from the first paragraph of the proof of Theorem 5.1.
The last clause is the operator identity on twice continuously differentiable real functions. -/
def DualGeneratorMilestone : Prop :=
  ∀ (s : ℂ) (n : ℕ) (x : ℝ),
    0 < dualEigenfunction s n x ∧
    dualGenerator s (n + 1) (dualEigenfunction s n) x =
      dualEigenvalue s n * dualEigenfunction s n x ∧
    (∀ f : ℝ → ℝ, ContDiff ℝ 2 f →
      dualGenerator s (n + 1) (fun y => dualEigenfunction s n y * f y) x /
        dualEigenfunction s n x - dualEigenvalue s n * f x = generator s n f x)

end HuaPickrell
