import ISDE.Approximation.FiniteWeakSpline
import ISDE.Approximation.FiniteWindowDensity
import ISDE.Approximation.GaussianBoundaryDensity
import ISDE.Approximation.PositiveUniformApprox

/-! The proofs of Theorem 2.23 and Corollary 2.25 for the actual
theta-one corner kernels. -/

open Filter MeasureTheory
open scoped Topology ZeroAtInfty

namespace ISDE.Approximation

open OrbitalBeta.Draft

/-- The uniform approximation on the signed ordered chamber from the
finite consecutive-window density and the smoothed boundary density. -/
theorem eventually_uniform_DACorner_approximation_of_densities
    (hfinite : FiniteOrderedWindowSplineIdentity) (hboundary : GaussianBoundaryOrderedSplineIdentity)
    (k : ℕ) (f : C₀(Row (k+1), ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ b : Row (n+(k+1)),
      ‖(∫ y, f y ∂boundaryDACorner k (embedOrbitalRow (n+k) b)) -
        (∫ y, f y ∂finiteDACorner k (n+k) (Nat.le_add_left k n) b)‖ < ε :=
  eventually_uniform_DACorner_approximation (finiteDACornerSplineIdentity_of_window hfinite)
    (boundaryDACornerSplineIdentity_of_gaussian hboundary) k f hε

/-- The corresponding supremum norm of the error on each positive link
test, with the paper's unscaled finite embedding. -/
theorem tendsto_positiveDACorner_c0_norm_of_densities
    (hfinite : FiniteOrderedWindowSplineIdentity) (hboundary : GaussianBoundaryOrderedSplineIdentity)
    (k : ℕ) (f : C₀(WFin (k+1), ℝ)) :
    Tendsto (fun n =>
      ‖c0Kernel (positiveFiniteDACorner k (n+k) (Nat.le_add_left k n))
          (preservesC0_positiveFiniteDACorner k (n+k) (Nat.le_add_left k n)) f -
        pullbackUnscaled (Nat.succ_pos (n+k))
          (c0Kernel (positiveBoundaryLink k) (preservesC0_positiveBoundaryLink k) f)‖)
      atTop (𝓝 0) :=
  tendsto_positiveDACorner_c0_norm (finiteDACornerSplineIdentity_of_window hfinite)
    (boundaryDACornerSplineIdentity_of_gaussian hboundary) k f

/-- Theorem 2.23 for the actual signed corner kernels, with (56)
discharged by Olshanski's finite induction. -/
theorem eventually_uniform_DACorner_approximation_of_gaussian
    (hboundary : GaussianBoundaryOrderedSplineIdentity)
    (k : ℕ) (f : C₀(Row (k+1), ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ b : Row (n+(k+1)),
      ‖(∫ y, f y ∂boundaryDACorner k (embedOrbitalRow (n+k) b)) -
        (∫ y, f y ∂finiteDACorner k (n+k) (Nat.le_add_left k n) b)‖ < ε :=
  eventually_uniform_DACorner_approximation_of_densities finiteOrderedWindowSplineIdentity
    hboundary k f hε

/-- The uniform approximation of Theorem 2.23 on the signed chamber.
Both ordinary density inputs have been proved for the theta-one kernels. -/
theorem eventually_uniform_DACorner_approximation_thetaOne
    (k : ℕ) (f : C₀(Row (k+1), ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ b : Row (n+(k+1)),
      ‖(∫ y, f y ∂boundaryDACorner k (embedOrbitalRow (n+k) b)) -
        (∫ y, f y ∂finiteDACorner k (n+k) (Nat.le_add_left k n) b)‖ < ε :=
  eventually_uniform_DACorner_approximation_of_gaussian gaussianBoundaryOrderedSplineIdentity k f hε

/-- The positive-chamber norm limit of Corollary 2.25 for the
unscaled finite embeddings and the actual theta-one kernels. -/
theorem tendsto_positiveDACorner_c0_norm_thetaOne
    (k : ℕ) (f : C₀(WFin (k+1), ℝ)) :
    Tendsto (fun n =>
      ‖c0Kernel (positiveFiniteDACorner k (n+k) (Nat.le_add_left k n))
          (preservesC0_positiveFiniteDACorner k (n+k) (Nat.le_add_left k n)) f -
        pullbackUnscaled (Nat.succ_pos (n+k))
          (c0Kernel (positiveBoundaryLink k) (preservesC0_positiveBoundaryLink k) f)‖)
      atTop (𝓝 0) :=
  tendsto_positiveDACorner_c0_norm_of_densities finiteOrderedWindowSplineIdentity
    gaussianBoundaryOrderedSplineIdentity k f

end ISDE.Approximation
