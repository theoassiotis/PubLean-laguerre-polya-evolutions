import ISDE.Approximation.C0Tests
import ISDE.Approximation.DilationLimit
import ISDE.Intertwiners.OrbitalLinks

/-! The ordered-kernel conclusion of Theorem 2.23 of arXiv:2408.00717v2.
The two concrete spline density identities are isolated as hypotheses. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ContDiff Topology ZeroAtInfty

namespace ISDE.Approximation

open OrbitalBeta.Draft OrbitalBeta.Foundations



def FiniteDACornerSplineIdentityAt (k : ℕ) : Prop :=
  ∀ (n : ℕ) (_ : 0 < n) (b : Row (n + (k + 1)))
      (g : (Fin (k + 1) → ℝ) → ℝ) (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g),
    (∫ y, g y ∂symmetrizeRowMeasure (finiteDACorner k (n + k) (Nat.le_add_left k n) b)) =
      weakSplineDeterminant (fun i => rankOneSpline (splinePrefix (n := n) b.val i))
        (vandermondeTest hg hs)

def FiniteDACornerSplineIdentity : Prop := ∀ k, FiniteDACornerSplineIdentityAt k



def BoundaryDACornerSplineIdentityAt (k : ℕ) : Prop :=
  ∀ (w : Omega) (g : (Fin (k + 1) → ℝ) → ℝ)
      (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g),
    (∫ y, g y ∂symmetrizeRowMeasure (boundaryDACorner k w)) =
      weakSplineDeterminant (fun _ => finiteDiagonalLaw thetaOne w) (vandermondeTest hg hs)

def BoundaryDACornerSplineIdentity : Prop := ∀ k, BoundaryDACornerSplineIdentityAt k

/-- Given (58) and (63) in the weak interpretation, the spline comparison
proves the uniform approximation of the ordered kernels on `C₀` tests. -/
theorem eventually_uniform_DACorner_approximation_at (k : ℕ)
    (hfinite : FiniteDACornerSplineIdentityAt k) (hboundary : BoundaryDACornerSplineIdentityAt k)
    (f : C₀(Row (k + 1), ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ b : Row (n + (k + 1)),
      ‖(∫ y, f y ∂boundaryDACorner k (embedOrbitalRow (n + k) b)) -
        (∫ y, f y ∂finiteDACorner k (n + k) (Nat.le_add_left k n) b)‖ < ε := by
  let p (n : ℕ) (b : Row (n + (k + 1))) :=
    (boundaryDACorner k (embedOrbitalRow (n + k) b)).toProbabilityMeasure
  let q (n : ℕ) (b : Row (n + (k + 1))) :=
    (finiteDACorner k (n + k) (Nat.le_add_left k n) b).toProbabilityMeasure
  have happ : UniformSmoothTestApprox
      (fun n b => (symmetrizeRowMeasure (p n b : Measure (Row (k + 1)))).toProbabilityMeasure)
      (fun n b => (symmetrizeRowMeasure (q n b : Measure (Row (k + 1)))).toProbabilityMeasure) := by
    intro g hg hs e he
    filter_upwards [eventually_gt_atTop (0 : ℕ),
      eventually_uniform_boundary_splineDeterminant (k + 1) hg hs he] with n hn hdet
    intro b
    change ‖(∫ y, g y ∂symmetrizeRowMeasure (boundaryDACorner k (embedOrbitalRow (n+k) b))) -
      (∫ y, g y ∂symmetrizeRowMeasure (finiteDACorner k (n+k) (Nat.le_add_left k n) b))‖ < e
    rw [hboundary, hfinite n hn, finiteDiagonalLaw_embedOrbitalRow]
    exact hdet b.val
  exact eventually_uniform_ordered_c0_of_symmetric_smooth (p := p) (q := q) happ f hε

/-- The ordered-kernel uniform approximation in every fixed rank. -/
theorem eventually_uniform_DACorner_approximation
    (hfinite : FiniteDACornerSplineIdentity) (hboundary : BoundaryDACornerSplineIdentity)
    (k : ℕ) (f : C₀(Row (k + 1), ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ b : Row (n + (k + 1)),
      ‖(∫ y, f y ∂boundaryDACorner k (embedOrbitalRow (n + k) b)) -
        (∫ y, f y ∂finiteDACorner k (n + k) (Nat.le_add_left k n) b)‖ < ε :=
  eventually_uniform_DACorner_approximation_at k (hfinite k) (hboundary k) f hε

end ISDE.Approximation
