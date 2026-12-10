module

public import OrbitalBeta.Boundary.InfinityMixture
public import OrbitalBeta.Boundary.TailBoundaryMap
public import OrbitalBeta.Boundary.InfinityDiagonal
public import OrbitalBeta.Boundary.TailExtremality
public import OrbitalBeta.Foundations.BoundaryPowerSums
public import OrbitalBeta.Foundations.DiagonalIdentifiability
public import OrbitalBeta.Foundations.FiniteBottomLaw
public import OrbitalBeta.Foundations.DixonAndersonDensity
public import OrbitalBeta.Foundations.FiniteTail
public import OrbitalBeta.Foundations.WeightedTraceRatio
public import OrbitalBeta.Foundations.TraceMoments

/-! Checked infinity components and finite-theta foundations. This module
supplies no inhabitant of the complete all-theta classification targets. -/
@[expose] public section
open MeasureTheory ProbabilityTheory
namespace OrbitalBeta.Audit
open Draft Foundations

example (M : Law) (hM : Coherent (OrbitalBeta.dixonAnderson .infinity) M) :
    ∀ᵐ a ∂(M : Measure Array), OVLimit a (ovBoundary a) :=
  OrbitalBeta.coherent_infinity_ae_ovBoundary hM
example (ω : Omega) : ∃ a : Draft.Array, OVLimit a ω := exists_ovLimit ω
example (ω η : Omega)
    (h : ∀ p : ℕ, 0 < p → boundaryPowerSum ω p = boundaryPowerSum η p) : ω = η :=
  boundaryPowerSums_injective ω η h
example (t : PositiveTheta) :
    Continuous (fun ω : Omega => (finiteDiagonalLaw t ω).toProbabilityMeasure) :=
  continuous_finiteDiagonalLaw t
example (a : Draft.Array) (ha : ∀ n, a n = OrbitalBeta.derivativeRow (n+1) (a (n+1)))
    {ω : Omega} (hω : OVLimit a ω) :
    IIDDiagonal .infinity ω (Measure.dirac a).toProbabilityMeasure :=
  OrbitalBeta.iidDiagonal_infinity_of_derivative_consistent a ha hω

example : Classification .infinity (OrbitalBeta.dixonAnderson .infinity) OrbitalBeta.pureInfinity :=
  OrbitalBeta.classification_infinity
example : MixtureClassification (OrbitalBeta.dixonAnderson .infinity)
    OrbitalBeta.pureInfinity OrbitalBeta.mixInfinity := OrbitalBeta.mixtureClassification_infinity
example : BoundaryRecovery OrbitalBeta.pureInfinity OrbitalBeta.mixInfinity :=
  OrbitalBeta.boundaryRecovery_infinity

example (t : PositiveTheta) : Function.Injective (finiteDiagonalLaw t) :=
  finiteDiagonalLaw_injective t

#print axioms finiteDiagonalLaw_injective
#print axioms omega_eq_of_characteristic_eq
#print axioms OrbitalBeta.theorem113_infinity
#print axioms OrbitalBeta.theorem116_infinity
#print axioms OrbitalBeta.theorem36_infinity
#print axioms OrbitalBeta.classification_infinity
#print axioms OrbitalBeta.mixtureClassification_infinity
#print axioms OrbitalBeta.boundaryRecovery_infinity
#print axioms exists_derivative_consistent_ovLimit
#print axioms orbitalBetaExtension_coherent
#print axioms tendsto_lostTraceLaw_of_ovLimit
#print axioms OrbitalBeta.measurable_ovBoundary_arrayTailSigma
#print axioms OrbitalBeta.extremal_unique_ov_parameter_of_ae_hasOVLimit
#print axioms OrbitalBeta.extremal_infinity_iff
#print axioms hasOVLimit_of_derivative_consistent
#print axioms derivative_consistent_array_eq_of_ovLimit
#print axioms deterministicBoundary_of_derivative_consistent
#print axioms OrbitalBeta.iidDiagonal_infinity_of_derivative_consistent
#print axioms OrbitalBeta.almostSureOV_infinity
#print axioms OrbitalBeta.infinityBoundaryLaw_injective
#print axioms OrbitalBeta.measurableEmbedding_infinityParameter
#print axioms exists_ovLimit
#print axioms boundaryPowerSums_injective
#print axioms continuous_finiteDiagonalLaw
#print axioms dirichletWeights_eq_map_simplexDensity
#print axioms dixonAnderson_coordinates_density_strict
#print axioms integral_lostTrace
#print axioms variance_lostTrace
#print axioms OrbitalBeta.extremal_tail_zero_one

end OrbitalBeta.Audit
