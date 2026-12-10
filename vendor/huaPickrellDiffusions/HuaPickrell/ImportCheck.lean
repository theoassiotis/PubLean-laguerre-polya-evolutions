module

import HuaPickrell
import InterlacingDiffusions.BrownianLink
import LaguerreEvolution.Internal.ScalarBrownianConstruction

/-! Receiving-project imports and kernel-axiom checks of the adopted private results. -/

open MeasureTheory ProbabilityTheory

namespace HuaPickrell

theorem localItoImportCheck {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (D : BrownianBasis n Ω μ) (i : Fin n) (K : Time → Ω → ℝ)
    (hKa : StronglyAdapted D.filtration K)
    (hKc : ∀ᵐ ω ∂μ, Continuous (fun t => K t ω)) :
    StronglyAdapted D.filtration
      (LaguerreGeneral.Internal.continuousLocalIto (D.brownian i) D.filtration (D.adapted i)
        (D.coordinateIncrementIndependent i) K hKa hKc) :=
  (LaguerreGeneral.Internal.continuousLocalIto_spec (D.brownian i) D.filtration (D.adapted i)
    (D.coordinateIncrementIndependent i) K hKa hKc).1

#print axioms LaguerreGeneral.Internal.continuousLocalIto
#print axioms LaguerreGeneral.Internal.continuousLocalIto_spec
#print axioms HuaPickrell.localItoImportCheck

#check @LaguerreGeneral.Internal.ScalarBrownianConstruction.isBrownianReal_process
#check @LaguerreGeneral.Internal.scalar_ito_C2_continuous
#check @LaguerreGeneral.Internal.exists_bounded_lipschitz_vector_global_sde
#check @InterlacingDiffusions.weightedNormalizer_brownian
#check @InterlacingDiffusions.det_integrated_initialY_block
#check @InterlacingDiffusions.det_integrated_brownian_block

#print axioms HuaPickrell.exists_brownianBasis
#print axioms HuaPickrell.LocalIto.scalar_comp
#print axioms HuaPickrell.exists_clippedParticleSolution
#print axioms HuaPickrell.dualGeneratorMilestone
#print axioms HuaPickrell.weightedLink_normalizer
#print axioms HuaPickrell.RawIntertwining.weightedIntertwining_of_scalar_envelopes
#print axioms HuaPickrell.theorem51_of_scalarAnalyticInput

#check @InterlacingDiffusions.integral_determinantKernel_comp
#check @InterlacingDiffusions.integral_ordered_andreief
#check @InterlacingDiffusions.hTransform_semigroup
#check @OrbitalBeta.boundaryInterface
#check @OrbitalBeta.dixonAnderson_feller

#print axioms HuaPickrell.isHPSolution_pathwise_unique
#print axioms HuaPickrell.singularStartInput_iff_additive
#print axioms HuaPickrell.exists_strictAdditive_of_cutoff_paths
#print axioms HuaPickrell.AmbientStoppedIto.ambient_stopped_expectation_le_of_initial_bound
#print axioms HuaPickrell.measure_cutoff_failure_le
#print axioms HuaPickrell.exists_strictAdditiveFrom
#print axioms HuaPickrell.CoincidentStarts.exists_entranceCandidate_of_strict_family
#print axioms HuaPickrell.entranceCandidate_strict_positive
#print axioms HuaPickrell.singularStartInput
#print axioms HuaPickrell.BrownianFuture.future_indep
#print axioms HuaPickrell.BrownianFuture.joint_law_of_measurable
#print axioms HuaPickrell.AdditiveEuler.endpoint_eq_of_coordinate_equations
#print axioms HuaPickrell.EndpointSemigroup.restricted_joint_law
#print axioms HuaPickrell.realizes_hpMarkovSemigroup
#print axioms HuaPickrell.lemma42_of_canonicalInteriorDensities
#print axioms HuaPickrell.ScalarEndpoint.isScalarDiffusion_changeUniverse
#print axioms HuaPickrell.ScalarMoments.scalarPolynomialMoments_of_isScalarDiffusion
#print axioms HuaPickrell.ScalarReversal.scalarCDFDuality_of_isScalarDiffusion
#print axioms HuaPickrell.KilledAlternating.markov_setIntegral_collisionBy_eq_zero
#print axioms HuaPickrell.KilledDeterminant.killedDeterminant_test_volume
#print axioms HuaPickrell.ProductScalar.continuous_backwardAction
#print axioms HuaPickrell.KilledProductLaw.killedTerminalLaw_eq_withDensity
#print axioms HuaPickrell.KilledVandermonde.mean_one
#print axioms HuaPickrell.KilledDoobLaw.terminal_density_law
#print axioms HuaPickrell.ScalarGauge.weighted_killed_law_le
#print axioms HuaPickrell.ScalarGauge.affine_karlinMcGregor_pos
#print axioms HuaPickrell.proposition44
#print axioms HuaPickrell.lemma43
#print axioms HuaPickrell.lemma42
#print axioms HuaPickrell.theorem51
#print axioms HuaPickrell.corollary53
#print axioms HuaPickrell.canonicalBoundaryHP
#print axioms HuaPickrell.strongHP_terminal_eq_killedDoob
#print axioms HuaPickrell.canonical_hasHPInteriorDensity
#print axioms HuaPickrell.DoobGaugeCutoff.energy_F1
#print axioms HuaPickrell.VectorEulerGaugeLimit.likelihood_tendstoInMeasure
#print axioms HuaPickrell.DoobLocalizedLaw.localized_physical_tests
#print axioms HuaPickrell.lemma42_of_strict_kernel_identification
#print axioms HuaPickrell.DoobGenerator.vandermonde_doob_generator
#print axioms HuaPickrell.DoobGenerator.additiveGenerator_sinhVandermonde
#print axioms HuaPickrell.ScalarGauge.isScalarDiffusion_affine
#print axioms HuaPickrell.ScalarGauge.scalarDiffusionInput
#print axioms HuaPickrell.ScalarGauge.scalarAnalyticInput
#print axioms HuaPickrell.ScalarGauge.affine_density_composition
#print axioms HuaPickrell.ScalarGauge.primalInteriorSemigroup_density
#print axioms HuaPickrell.ScalarGauge.theorem51_of_finiteFeller
#print axioms HuaPickrell.exists_unique_scalarSolution_hp
#print axioms HuaPickrell.interior_vandermonde_eigenintegral
#print axioms HuaPickrell.hpInteriorSemigroup_density
#print axioms HuaPickrell.isFeller_of_realizes_and_fixedTime_continuity
#print axioms HuaPickrell.BlockConfluence.Many.tendsto_vandermonde_quotient_mixed
#print axioms HuaPickrell.proposition44_of_scalarInvariantInput
#print axioms HuaPickrell.ScalarSiegmund.scalarCDFDuality_of_reversed_realizations
#print axioms HuaPickrell.SpectralLink.existsUnique_spectralLink
#print axioms HuaPickrell.SpectralLink.mapsC0_canonical
#print axioms HuaPickrell.theorem51_of_scalarAnalyticInput_and_feller
#print axioms HuaPickrell.OrbitalBoundary.boundaryMatrixLaw_unique
#print axioms HuaPickrell.OrbitalBoundary.boundaryFourierIdentification_of_realisation
#print axioms HuaPickrell.OrbitalBoundary.scalarBoundaryEscape
#print axioms HuaPickrell.OrbitalBoundary.boundaryClassificationInput_of_orbital_and_fourier
#print axioms HuaPickrell.BoundaryLift.boundaryLiftingInput
#print axioms HuaPickrell.BoundaryHP.corollary53_of_finite_and_classification
#print axioms HuaPickrell.BoundaryMatrix.boundaryMatrixProbability_fourier
#print axioms HuaPickrell.BoundaryMatrix.orbitalLink_isBoundaryLink
#print axioms HuaPickrell.BoundaryMatrix.boundaryClassificationInput
#print axioms HuaPickrell.BoundaryMatrix.corollary53_of_finite

end HuaPickrell
