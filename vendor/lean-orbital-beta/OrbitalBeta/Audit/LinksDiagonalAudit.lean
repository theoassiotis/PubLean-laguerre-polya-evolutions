module

public import OrbitalBeta.Boundary.InfinityLinks
public import OrbitalBeta.Foundations.DiagonalMoments
public import OrbitalBeta.Foundations.CanonicalCoefficients
public import OrbitalBeta.Foundations.OVPowerSumsConverse
public import OrbitalBeta.Foundations.DiagonalKernel
public import OrbitalBeta.Foundations.DirichletMoments
public import OrbitalBeta.Foundations.WeightedTrace

/-! Exact consumers for the constructed links and the actual one-dimensional
diagonal candidate law. These do not assert existence of pure array laws. -/
@[expose] public section
open MeasureTheory ProbabilityTheory
namespace OrbitalBeta.Audit
open Draft Foundations

example (θ : Theta) : ∃! K : Links, IsDixonAnderson θ K :=
  OrbitalBeta.existsUnique_dixonAnderson θ
example (θ : Theta) (n : ℕ) :
    Continuous (fun b : Row (n+2) =>
      (OrbitalBeta.dixonAnderson θ n b).toProbabilityMeasure) :=
  OrbitalBeta.dixonAnderson_feller θ n
example (t : PositiveTheta) (ω : Omega) : GammaSeriesConverge t ω :=
  gammaSeriesConverge t ω
example (t : PositiveTheta) (ω : Omega) (x : ℝ) :
    charFun (finiteDiagonalLaw t ω) x = characteristic ω (.finite t) x :=
  charFun_finiteDiagonalLaw t ω x
example (t : PositiveTheta) (ω : Omega) :
    variance (id : ℝ → ℝ) (finiteDiagonalLaw t ω) = ω.delta / t.val :=
  variance_id_finiteDiagonalLaw t ω

example (a : Draft.Array) : HasOVLimit a ↔ PowerSumsConverge a :=
  hasOVLimit_iff_powerSumsConverge a
example (t : PositiveTheta) : Measurable (finiteDiagonalLaw t) :=
  measurable_finiteDiagonalLaw t

#print axioms hasOVLimit_iff_powerSumsConverge
#print axioms measurable_finiteDiagonalLaw
#print axioms finiteDiagonalKernel_apply
#print axioms integral_monomial_dirichletWeights
#print axioms integral_coordinate_dirichletWeights
#print axioms integral_coordinate_sq_dirichletWeights
#print axioms integral_coordinate_mul_dirichletWeights
#print axioms dixonAnderson_map_trace
#print axioms OrbitalBeta.existsUnique_dixonAnderson
#print axioms OrbitalBeta.dixonAnderson_spec
#print axioms OrbitalBeta.dixonAnderson_feller
#print axioms OrbitalBeta.dixonAnderson_collapsed
#print axioms OrbitalBeta.dixonAnderson_infinity
#print axioms OrbitalBeta.rowPolynomial_derivativeRow
#print axioms weightedRoots_exists
#print axioms continuous_weightedRoot
#print axioms weightLaw_ae_simplex
#print axioms gammaSeriesConverge
#print axioms charFun_finiteDiagonalLaw
#print axioms integral_id_finiteDiagonalLaw
#print axioms variance_id_finiteDiagonalLaw
#print axioms integral_sq_finiteDiagonalLaw
#print axioms tendsto_normalizedPowerSum_of_ovLimit
#print axioms deletionPolynomial_uniform_eq_derivative
#print axioms deterministicBoundary_of_canonical_representation

end OrbitalBeta.Audit
