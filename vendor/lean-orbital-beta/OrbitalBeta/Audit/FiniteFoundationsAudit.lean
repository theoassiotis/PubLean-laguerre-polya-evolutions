module

public import OrbitalBeta.Foundations.CoherentExtremality
public import OrbitalBeta.Foundations.OrbitalConditionalExpectation
public import OrbitalBeta.Boundary.CountableConditionalLimits
public import OrbitalBeta.Foundations.AlmostSureWeakConvergence
public import OrbitalBeta.Foundations.DiagonalFourthMoments
public import OrbitalBeta.Foundations.DirichletPolynomialMoments
public import OrbitalBeta.Foundations.TraceParameterRecovery

/-! Finite-positive foundations and generic conditional-limit infrastructure.
The complete finite-positive boundary classification is not asserted here. -/
@[expose] public section
open MeasureTheory ProbabilityTheory
namespace OrbitalBeta.Audit
open Draft Foundations

example : SigmaCompactSpace Omega := inferInstance
example : LocallyCompactSpace Omega := inferInstance
example (t : PositiveTheta) (ω : Omega) :
    (∫ x : ℝ, (x-ω.gamma1)^4 ∂finiteDiagonalLaw t ω) =
      3*(ω.delta/t.val)^2 + 6*fourthMass ω/t.val^3 :=
  integral_pow_four_centered_finiteDiagonalLaw t ω

#print axioms coherent_law_ext
#print axioms coherent_eq_orbitalBetaExtension
#print axioms coherentLawEquivMarginals
#print axioms orbitalBetaExtension_affine
#print axioms extremal_iff_coherent_and_extremalMarginals
#print axioms orbitalBetaExtension_extremal_iff
#print axioms coherent_condExp_prefix
#print axioms condExp_exists_tail_measurable_L2_limit
#print axioms OrbitalBeta.extremal_condExp_tail_L2_limit
#print axioms OrbitalBeta.extremal_countable_condExp_tail_subsequence
#print axioms ae_tendsto_probabilityMeasure_of_forall_integral_separable
#print axioms memLp_four_id_finiteDiagonalLaw
#print axioms integral_pow_four_centered_finiteDiagonalLaw
#print axioms integral_pow_four_centered_finiteDiagonalLaw_le_variance_sq
#print axioms integral_homogeneous_dirichletWeights
#print axioms integral_weightedTrace_pow_four_dirichletWeights_centered
#print axioms integral_weightedTrace_pow_four_le_variance_sq
#print axioms isCompact_omegaBox
#print axioms exists_nat_mem_omegaBox
#print axioms omegaBox_mem_nhds
#print axioms exists_ov_subsequence_of_bounded_statistics
#print axioms ovLimit_of_bounded_statistics_of_gammaTraceLaw_convergence

end OrbitalBeta.Audit
