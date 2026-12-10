import ISDE.Finite.PhysicalDoobIdentification
import ISDE.Intertwiners.PositiveGenerator

/-! The Feller boundary semigroup for the actual finite inverse-Laguerre
spectral semigroups. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace ISDE

open ISDE.Finite

/-- The positive Feller boundary of the actual finite spectral dynamics. -/
noncomputable def inverseLaguerreBoundarySemigroup (η : ℝ) : MarkovSemigroup OmegaPlus :=
  positiveBoundarySemigroup (fun n => finiteMatrixEigenvalueSemigroup η (n+1))
    (finiteMatrixEigenvalueSemigroup_intertwines η)

theorem isFeller_inverseLaguerreBoundarySemigroup (η : ℝ) :
    IsFeller (inverseLaguerreBoundarySemigroup η) :=
  positiveBoundarySemigroup_isFeller _ _ (fun n => isFeller_finiteMatrixEigenvalueSemigroup η (n+1))

theorem inverseLaguerreBoundarySemigroup_intertwines (η : ℝ) (t : ℝ≥0) (n : ℕ) :
    positiveBoundaryLink n ∘ₖ (inverseLaguerreBoundarySemigroup η).kernel t =
      (finiteMatrixEigenvalueSemigroup η (n+1)).kernel t ∘ₖ positiveBoundaryLink n :=
  positiveOrbitalProbabilityBoundary.boundaryMarkovSemigroup_intertwines
    (fun n => finiteMatrixEigenvalueSemigroup η (n+1)) (finiteMatrixEigenvalueSemigroup_intertwines η) t n

theorem inverseLaguerreBoundarySemigroup_unique (η : ℝ) (Q : MarkovSemigroup OmegaPlus)
    (hQ : ∀ t n, positiveBoundaryLink n ∘ₖ Q.kernel t =
      (finiteMatrixEigenvalueSemigroup η (n+1)).kernel t ∘ₖ positiveBoundaryLink n) (t : ℝ≥0) :
    Q.kernel t = (inverseLaguerreBoundarySemigroup η).kernel t :=
  positiveOrbitalProbabilityBoundary.boundaryMarkovSemigroup_unique
    (fun n => finiteMatrixEigenvalueSemigroup η (n+1)) (finiteMatrixEigenvalueSemigroup_intertwines η) Q
    (fun n u => hQ u n) t

end ISDE
