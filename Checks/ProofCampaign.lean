import LaguerrePolyaEvolutions

open MeasureTheory ProbabilityTheory
open GLNSpde.Draft LaguerrePolyaEvolutions

example (R : ℝ) : IsCompact {g : EPlus | positiveGamma g ≤ R} :=
  isCompact_positiveGammaSublevel R

example (R : ℝ) : IsCompact {g : E | signedGamma g ^ 2 + signedDelta g ≤ R} :=
  isCompact_signedSizeSublevel R

example {μ ν : Measure EPlus} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (n : ℕ) (q : Fin n → PositiveRational),
      (∫ g, positiveProductProbe g (fun i => ((q i).1 : ℝ)) ∂μ) =
        ∫ g, positiveProductProbe g (fun i => ((q i).1 : ℝ)) ∂ν) : μ = ν :=
  positiveMeasure_eq_of_rational_product_integrals h

example {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (n : ℕ) (q : Fin n → NonzeroRational),
      (∫ g, signedProductProbe g (fun i => ((q i).1 : ℝ)) ∂μ) =
        ∫ g, signedProductProbe g (fun i => ((q i).1 : ℝ)) ∂ν) : μ = ν :=
  signedMeasure_eq_of_rational_product_integrals h

example (hUnique : ExpNegWeakPathLawUnique) (hReference : AhnReferenceCoordinateLaw) :
    corollary1_4 := corollary1_4_of_weakUniqueness_and_referenceCoordinateLaw hUnique hReference

example (h : signedDualMixedExternalInput) : signedDualExternalInput :=
  signedDualExternalInput_iff_mixed.mpr h

example {θ : ℝ} {κ : PositiveBranch} (h : PositiveProductResidualLocalMartingale θ κ) :
    PositiveChamberDuality θ κ := positiveChamberDuality_of_productResidualLocalMartingale h

example (hUnique : ExpNegWeakPathLawUnique) (hMatrix : AhnIdentityFiniteMatrixLink)
    {X : PathFamily UpsilonPlus}
    (hLimit : glEnhancedPathLimit (fun _ x => GLNSpde.closedGLFiniteLaw 0 x) X) : corollary1_4 :=
  corollary1_4_of_jointEnhancedLimit hUnique hMatrix hLimit

example (hGL : GLEnhancedPathLimitInput) (hRV : RiderValkoEnhancedPathLimitInput)
    (hHP : HuaPickrellEnhancedPathLimitInput) (hMixed : signedDualMixedExternalInput) : theorem1_2 :=
  theorem1_2_of_enhancedPathLimits_and_mixedSignedDual hGL hRV hHP hMixed

#print axioms signedWeakSolution_isComplexLocalMartingale_iteratedDeriv
#print axioms signedResidual_normSq_compensated_localMartingale
#print axioms condExp_mul_increments_eq_compensator
#print axioms reciprocal_positive_drift
#print axioms reciprocal_signed_drift
#print axioms signed_probe_cross_covariation
#print axioms positive_product_drift_eq_generator
#print axioms signed_product_drift_eq_generator
#print axioms setIntegral_probe_evolution
#print axioms exists_probeDuality_of_distinct_tests
#print axioms exists_positive_transitionKernel
#print axioms exists_signed_transitionKernel
#print axioms OriginalFiltrationMarkovTerminals.toMarkov
#print axioms pathLaw_eq_of_originalFiltrationMarkovTerminals
#print axioms theorem1_2_of_chamberDuality
#print axioms exp_ahnScale
#print axioms positiveRootPathLaw_eq_ahnExp_of_prefixConvergence
#print axioms orderedPositiveZeros_reciprocal
#print axioms corollary1_4_of_theorem1_2_positive_and_referenceCoordinateLaw
#print axioms signedWeakSolution_isComplexLocalMartingale_mixedCovariation
#print axioms signedGammaResidual_sq_compensated_isLocalMartingale
#print axioms signedSizeCovarianceCoefficient_re_le
#print axioms integral_squaredMesh_sq_le_of_bounded_martingale
#print axioms integral_weighted_compensated_mesh_sq_le
#print axioms exists_bound_signedProbeOperator_chamber
#print axioms hasSpatialJets_average_of_envelope
#print axioms positiveDualLaw_backward_to_endpoints
#print axioms signedDualExternalInput_iff_mixed
#print axioms positiveRationalProducts_generate_borel
#print axioms signedRationalProducts_generate_borel
#print axioms exists_positive_markovSemigroup_of_probeDuality
#print axioms exists_signed_markovSemigroup_of_probeDuality
#print axioms positiveRootPathLaw_eq_ahnExp_of_finiteMatrixIdentification_and_enhancedLimit
#print axioms isComplexLocalMartingale_rightCont
#print axioms gl_admitsLaw_of_solvesSPDE
#print axioms riderValko_admitsLaw_of_solvesSPDE
#print axioms huaPickrell_admitsLaw_of_solvesSPDE
#print axioms martingale_finiteVariationProduct
#print axioms martingale_quadratic_mesh_tendstoInMeasure
#print axioms hasFDerivAt_positiveProductProbe
#print axioms hasFDerivAt_signedProbeGradient
#print axioms positiveChamberDuality_of_productResidualLocalMartingale
#print axioms signed_second_moment_lintegral_bound
#print axioms ahnReferenceCoordinateLaw_of_jointEnhancedLimit
#print axioms theorem1_2_of_positiveProductResidual_and_mixedSignedDual
#print axioms corollary1_4_of_productResidual_and_jointEnhancedLimit
#print axioms ahnReferenceCoordinateLaw_of_identityEnhancedLimit
#print axioms gl_admitsLaw_of_enhancedPathLimit
#print axioms positive_weakExistence_of_enhancedPathLimits
#print axioms signed_weakExistence_of_enhancedPathLimits
#print axioms positiveEvaluationResidual_stoppedMartingale
#print axioms positiveEvaluationBracket_stoppedCompensatedMartingale
#print axioms weighted_compensated_cross_mesh_tendstoInMeasure
#print axioms vector_martingale_taylor_remainder_tendstoInMeasure
#print axioms bounded_stopped_local_martingale_L2_maximal_initial_event
#print axioms signedGammaSquareResidual_martingale_of_bounded
#print axioms signedDeltaResidual_isLocalMartingale_of_square
#print axioms signedEventJets_forwardEquation
#print axioms SignedDualLawSpec.backward_on_chamber
#print axioms signedChamberDuality_of_productResidualLocalMartingale
#print axioms SignedProductStoppedSecondMomentControls.horizonEnvelopes
#print axioms theorem1_2_of_enhancedPathLimits_and_stoppedMomentControls
#print axioms SignedStoppedEnergyData.toMomentControl
#print axioms theorem1_2_of_enhancedPathLimits_and_stoppedEnergy
#print axioms contDiff_positiveEvaluationProductTest
#print axioms hasDerivAt_deriv_positiveEvaluationInverse
#print axioms signedGammaSquareResidual_isLocalMartingale_of_initial_masks
#print axioms setIntegral_weighted_martingale_mesh_eq_zero
#print axioms setIntegral_weighted_compensated_cross_mesh_eq_zero
#print axioms integral_vector_quadratic_mesh_sq_le_of_lipschitz_drift
#print axioms tendsto_setIntegral_vectorTaylor_of_quadraticSecondMomentBound
#print axioms signedSizeResidual_isLocalMartingale_of_traceSquare
#print axioms martingale_shifted_compensated_product
#print axioms weightedPrimitiveMeshSum_tendsto_setIntegral
#print axioms setIntegral_itoResidual_eq_zero
#print axioms BoundedItoData.itoResidual_martingale
#print axioms positiveProductResidualLocalMartingale
#print axioms signedProductResidualLocalMartingale_proved
#print axioms theorem1_2_positive_of_enhancedPathLimits
#print axioms theorem1_2_of_enhancedPathLimits_and_signedStoppedEnergy
#print axioms corollary1_4_of_identityFiniteMatrixLink_and_glEnhancedPathLimit
#print axioms signedGammaSquareResidual_isLocalMartingale
#print axioms signedDeltaResidual_isLocalMartingale
#print axioms signedSizeResidual_isLocalMartingale
#print axioms BoundedItoData.itoResidual_square_martingale
#print axioms signedJetStopped_boundedItoData
#print axioms signedSizeJetTest_squareDensity
#print axioms signedSizeSquareResidual_isLocalMartingale
#print axioms signedSizeCharacteristics_of_weakSolution
#print axioms SignedSizeCharacteristics.toStoppedEnergyData
#print axioms signedProductStoppedEnergyInput_proved
#print axioms signedChamberDuality_of_mixedSignedDual
#print axioms theorem1_2_of_weakExistence_and_mixedSignedDual
#print axioms theorem1_2_of_enhancedPathLimits_and_mixedSignedDual
#print axioms positive_markovSemigroup_of_enhancedPathLimits
#print axioms signed_markovSemigroup_of_enhancedPathLimit_and_mixedSignedDual
#print axioms positive_pathLaw_eq_of_enhancedPathLimits
#print axioms signed_pathLaw_eq_of_enhancedPathLimit_and_mixedSignedDual
#print axioms boundedGrowth_L2_initial_event_bound
#print axioms abs_signedSizePowerDrift_le
#print axioms signedSizePowerPath_prefixNorm_eq_iSup
#print axioms signedWeakSolution_higherMoment_bound
