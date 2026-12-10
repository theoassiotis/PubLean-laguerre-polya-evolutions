import ISDE.Approximation.GaussianDiagonalDensity
import ISDE.Approximation.BoundaryRadialFourier
import ISDE.Approximation.SmoothTestDensity

/-! Proposition 2.38 and equation (63) of arXiv:2408.00717v2 for the
actual theta-one boundary corner law. -/

open Filter MeasureTheory
open scoped ContDiff ENNReal

namespace ISDE.Approximation

open OrbitalBeta.Draft

/-- The Gaussian-regularized boundary kernel has the ordinary ordered
spline-derivative density, with the same scalar marginal in every row. -/
theorem gaussianBoundaryOrderedSplineIdentity : GaussianBoundaryOrderedSplineIdentity := by
  intro k w ε hε
  let p := gaussianDiagonalDensity w ε
  let a := gaussianRegularize w ε
  have hp : ContDiff ℝ ∞ p := contDiff_gaussianDiagonalDensity w ε hε
  have hi : Integrable p := integrable_gaussianDiagonalDensity w ε hε
  have hpos : ∀ x, 0 ≤ p x := gaussianDiagonalDensity_nonneg w ε
  have hscalar : finiteDiagonalLaw thetaOne a = volume.withDensity (fun x => ENNReal.ofReal (p x)) :=
    finiteDiagonalLaw_gaussianRegularize_eq_withDensity w ε hε
  let f : Fin (k+1) → ℝ → ℝ := fun _ => p
  obtain ⟨hw, hμ⟩ := orderedDensity_of_symmetric_smoothTests (boundaryDACorner k a)
    (orderedSplineWeight f) (continuous_orderedSplineWeight f (fun _ => hp))
    (orderedSplineWeight_comp_perm f) (fun g hg hs hperm => by
      rw [integral_boundaryDACorner_eq_weakSplineDeterminant k a hg hs hperm]
      simp_rw [hscalar]
      exact (integral_orderedSplineWeight_eq_weakSplineDeterminant f
        (fun _ => hp) (fun _ => hi) (fun _ => hpos) hg hs).symm)
  exact ⟨p, hp, hi, hpos, hscalar, Eventually.of_forall hw, hμ⟩

end ISDE.Approximation
