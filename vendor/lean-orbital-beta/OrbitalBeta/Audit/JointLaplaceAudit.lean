module

public import OrbitalBeta.Foundations.FiniteJointLaplaceAnalytic

/-! Actual joint-transform boundedness, the analytic estimate corresponding
to source Proposition6.8. No Bessel identity or product limit is asserted. -/
@[expose] public section
open MeasureTheory
namespace OrbitalBeta.Audit
open Draft Foundations

example (t : PositiveTheta) {a : Draft.Array} {ω : Omega} (hω : OVLimit a ω) (K : ℕ)
    (E : Set (Fin K → ℂ)) (hE : IsCompact E)
    (hstrip : E ⊆ finiteJointLaplaceStrip t ω K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hK : K ≤ n+1) (z : Fin K → ℂ),
      z ∈ E → ‖finiteJointDiagonalLaplace t n K (a n) hK z‖ ≤ C :=
  uniform_finiteJointDiagonalLaplace_bound_on_compact t hω K E hE hstrip

#print axioms integrable_finiteJointDiagonalIntegrand
#print axioms norm_finiteJointDiagonalLaplace_le_trace_exp_abs
#print axioms uniform_finiteJointDiagonalLaplace_bound_of_ovLimit
#print axioms uniform_finiteJointDiagonalLaplace_bound_on_compact
#print axioms hasFDerivAt_finiteJointDiagonalLaplace
#print axioms differentiable_finiteJointDiagonalLaplace

end OrbitalBeta.Audit
