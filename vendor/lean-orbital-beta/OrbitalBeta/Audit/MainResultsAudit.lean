module
public import OrbitalBeta.Boundary.MainResults

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
open OrbitalBeta OrbitalBeta.Draft
example :
  OmegaBorelCompatibility ∧
  ∀ θ : Theta,
    (∃! K : Links, IsDixonAnderson θ K) ∧
    ∃ (K : Links) (pure : Omega → Law) (mix : ProbabilityMeasure Omega → Law),
      IsDixonAnderson θ K ∧ Classification θ K pure ∧
      MixtureClassification K pure mix ∧ BoundaryRecovery pure mix ∧
      ∀ mix' : ProbabilityMeasure Omega → Law,
        MixtureClassification K pure mix' → mix' = mix := mainResults

example :
  ∀ θ : Theta,
    (∃! K : Links, IsDixonAnderson θ K) ∧
    ∃ (K : Links) (pure : Omega → Law), IsDixonAnderson θ K ∧ Classification θ K pure := theorem113

example :
  OmegaBorelCompatibility ∧ ∀ θ : Theta,
    ∃ (K : Links) (pure : Omega → Law),
      IsDixonAnderson θ K ∧ Classification θ K pure ∧
      ∃! mix : ProbabilityMeasure Omega → Law, MixtureClassification K pure mix := theorem116

example :
  ∀ θ : Theta, ∃ (K : Links) (pure : Omega → Law)
    (mix : ProbabilityMeasure Omega → Law),
    IsDixonAnderson θ K ∧ Classification θ K pure ∧
    MixtureClassification K pure mix ∧ BoundaryRecovery pure mix := theorem36

example (t : PositiveTheta) : BoundaryInterface t := boundaryInterface t
example (t : PositiveTheta) (ω : Omega) :
    Extremal (boundaryInterface t).links ((boundaryInterface t).pure ω) :=
  (boundaryInterface t).classification.1 ω
example (t : PositiveTheta) :
    MixtureClassification (boundaryInterface t).links (boundaryInterface t).pure (boundaryInterface t).mix :=
  (boundaryInterface t).mixture
example (t : PositiveTheta) :
    BoundaryRecovery (boundaryInterface t).pure (boundaryInterface t).mix := (boundaryInterface t).recovery
example (t : PositiveTheta) : PrescribedBoundaryExport t (boundaryInterface t) := prescribedBoundary t
example (t : PositiveTheta) : PureDiagonalExport t (boundaryInterface t) := pureBoundaryDiagonal t
example (t : PositiveTheta) :
    ∀ (ω : Omega) (P Q : Law), Coherent (dixonAnderson (.finite t)) P →
      Coherent (dixonAnderson (.finite t)) Q →
      Foundations.diagonalLaw P = Foundations.iidDiagonalLaw t ω →
      Foundations.diagonalLaw Q = Foundations.iidDiagonalLaw t ω → P = Q := coherentIIDDiagonalUnique t


-- Eventwise measurability and integration use the same pure/mix data.
example (t : PositiveTheta) (E : Set Array) (hE : MeasurableSet E) :
    Measurable (fun ω => ((boundaryInterface t).pure ω : Measure Array) E) :=
  (boundaryInterface t).mixture.1 E hE
example (t : PositiveTheta) (ν : ProbabilityMeasure Omega) (E : Set Array)
    (hE : MeasurableSet E) :
    ((boundaryInterface t).mix ν : Measure Array) E =
      ∫⁻ ω, ((boundaryInterface t).pure ω : Measure Array) E ∂(ν : Measure Omega) :=
  ((boundaryInterface t).mixture.2.1 ν).2 E hE
example (t : PositiveTheta) :
    Function.Injective (boundaryInterface t).mix := (boundaryInterface t).mixture.2.2.1
example (t : PositiveTheta) :
    ∃ limit : Array → Omega, Measurable limit ∧
      (∀ ω, ∀ᵐ a ∂((boundaryInterface t).pure ω : Measure Array), OVLimit a ω) ∧
      ∀ ν : ProbabilityMeasure Omega,
        (∀ᵐ a ∂((boundaryInterface t).mix ν : Measure Array), OVLimit a (limit a)) ∧
        Measure.map limit ((boundaryInterface t).mix ν : Measure Array) = (ν : Measure Omega) :=
  (boundaryInterface t).recovery

#print axioms OrbitalBeta.boundaryInterfaceOfPairFourierAndIIDUnique
#print axioms OrbitalBeta.mainResults_of_pairFourier_and_iidUnique
#print axioms OrbitalBeta.theorem113_of_pairFourier_and_iidUnique
#print axioms OrbitalBeta.theorem116_of_pairFourier_and_iidUnique
#print axioms OrbitalBeta.theorem36_of_pairFourier_and_iidUnique
#print axioms OrbitalBeta.CoherentIIDDiagonalUnique
#print axioms OrbitalBeta.extremal_of_iid_diagonalLaw_of_restricted_unique
#print axioms OrbitalBeta.existsUnique_coherent_iidDiagonalLaw_of_restricted_unique
#print axioms OrbitalBeta.pureOfIIDDiagonalInputs
#print axioms OrbitalBeta.pureOfIIDDiagonalInputs_spec
#print axioms OrbitalBeta.classification_of_iidDiagonalInputs
#print axioms OrbitalBeta.orbitalPrefixAt_tendsto_of_iidDiagonalInputs
#print axioms OrbitalBeta.orbitalPrefixLaw_tendsto_of_iidDiagonalInputs
#print axioms OrbitalBeta.boundaryInterfaceOfIIDDiagonalInputs
#print axioms OrbitalBeta.coherentIIDDiagonalUnique
#print axioms OrbitalBeta.boundaryInterface
#print axioms OrbitalBeta.mainResults
#print axioms OrbitalBeta.theorem113
#print axioms OrbitalBeta.theorem116
#print axioms OrbitalBeta.theorem36
#print axioms OrbitalBeta.prescribedBoundary
#print axioms OrbitalBeta.pureBoundaryDiagonal
#print axioms OrbitalBeta.tendsto_lastTwoDiagonalFourier_of_ovLimit
#print axioms OrbitalBeta.orbitalPairFourierLimit
#print axioms OrbitalBeta.orbitalJointFourierLimit
#print axioms OrbitalBeta.orbitalJointDiagonalLimit
#print axioms OrbitalBeta.Foundations.integrable_eval_of_exp_norm
#print axioms OrbitalBeta.Foundations.integrable_exp_norm_of_coordinate_exp_abs
#print axioms OrbitalBeta.Foundations.coherent_integrable_eval_row_of_iid_diagonalLaw
#print axioms OrbitalBeta.Foundations.integrable_eval_diagonal_of_iid_diagonalLaw
#print axioms OrbitalBeta.Foundations.coherent_integrable_eval_prefixDiagonal_of_iid_diagonalLaw
#print axioms OrbitalBeta.Foundations.integral_eval_diagonal_eq_of_diagonalLaw_eq
#print axioms OrbitalBeta.Foundations.coherent_integral_eval_row_eq_diagonal_moment
#print axioms OrbitalBeta.Foundations.coherent_integral_eval_row_eq_of_iid_diagonalLaw
#print axioms OrbitalBeta.Foundations.dirichletTraceRowScale_pos
#print axioms OrbitalBeta.Foundations.dirichletTraceTailMass_toReal_pos
#print axioms OrbitalBeta.Foundations.exp_row_norm_le_trace_integral
#print axioms OrbitalBeta.Foundations.integrable_exp_row_norm_of_trace_mixture
#print axioms OrbitalBeta.Foundations.coherent_dirichletTrace_mixture_eq_first_diagonal
#print axioms OrbitalBeta.Foundations.coherent_integrable_exp_row_norm_of_first_diagonal
#print axioms OrbitalBeta.Foundations.exists_integrable_exp_row_norm_of_iid_diagonalLaw
#print axioms OrbitalBeta.Foundations.norm_characteristic_exponential_sub_le
#print axioms OrbitalBeta.Foundations.norm_charFun_map_sub_le_integral_abs_sub
#print axioms OrbitalBeta.Foundations.integral_abs_mul_le_sqrt_sq_moments
#print axioms OrbitalBeta.Foundations.memLp_two_normalizedGammaTrace
#print axioms OrbitalBeta.Foundations.integral_normalizedGammaTrace_sq
#print axioms OrbitalBeta.Foundations.gammaAverage_ae_pos
#print axioms OrbitalBeta.Foundations.unnormalizedGammaTrace_sub_normalized_ae
#print axioms OrbitalBeta.Foundations.integral_abs_normalizedGammaTrace_sub_unnormalized_le
#print axioms OrbitalBeta.Foundations.norm_charFun_dirichlet_sub_gammaTrace_le
#print axioms OrbitalBeta.Foundations.Ioo_subset_interior_integrableExpSet_of_integrable_exp_abs
#print axioms OrbitalBeta.Foundations.measure_eq_of_exponential_abs_moments
#print axioms OrbitalBeta.Foundations.probabilityMeasure_eq_of_exponential_abs_moments
#print axioms OrbitalBeta.Foundations.integrable_exp_abs_linearMap_of_exp_norm
#print axioms OrbitalBeta.Foundations.exists_exp_abs_moment_map_linearMap
#print axioms OrbitalBeta.Foundations.measure_eq_of_exponential_norm_projection_moments
#print axioms OrbitalBeta.Foundations.finiteTraceCharacteristic
#print axioms OrbitalBeta.Foundations.measurable_finiteTraceCharacteristic
#print axioms OrbitalBeta.Foundations.norm_finiteTraceCharacteristic_le_one
#print axioms OrbitalBeta.Foundations.integrable_finiteTraceCharacteristic
#print axioms OrbitalBeta.Foundations.finiteTraceSecondMoment_nonneg
#print axioms OrbitalBeta.Foundations.memLp_two_sqrt_of_integrable_nonneg
#print axioms OrbitalBeta.Foundations.integral_sqrt_le_sqrt_integral
#print axioms OrbitalBeta.Foundations.sum_signedRowGammaCoefficients_sub
#print axioms OrbitalBeta.Foundations.sum_sq_signedRowGammaCoefficients_sub
#print axioms OrbitalBeta.Foundations.norm_charFun_unnormalizedGammaTrace_sub_le_signedDistance
#print axioms OrbitalBeta.Foundations.norm_finiteTraceCharacteristic_sub_le
#print axioms OrbitalBeta.Foundations.finiteTraceStabilityScale
#print axioms OrbitalBeta.Foundations.integral_norm_finiteTraceCharacteristic_sub_le
#print axioms OrbitalBeta.Foundations.integral_norm_finiteTraceCharacteristic_sub_dixonAnderson_le
#print axioms OrbitalBeta.Foundations.finiteTraceSecondMoment_eq_gamma1_sq_add_variance
#print axioms OrbitalBeta.Foundations.tendsto_finiteTraceSecondMoment_of_ovLimit
#print axioms OrbitalBeta.Foundations.tendsto_finiteTraceCharacteristic_of_ovLimit
#print axioms OrbitalBeta.Foundations.tendsto_finiteTraceStabilityScale_of_ovLimit
#print axioms OrbitalBeta.Foundations.tendsto_integral_norm_finiteTraceCharacteristic_sub_of_ovLimit
#print axioms OrbitalBeta.Foundations.finitePrefixDiagonalLaw_map_perm
#print axioms OrbitalBeta.Foundations.integral_firstPair_eq_lastTwo
#print axioms OrbitalBeta.Foundations.orbitalPrefixJointFourier_pair_eq_lastTwo
#print axioms OrbitalBeta.Foundations.gammaCoordinateIndex
#print axioms OrbitalBeta.Foundations.gammaCoordinateIndex_injective
#print axioms OrbitalBeta.Foundations.measurable_normalizedGammaCoordinate
#print axioms OrbitalBeta.Foundations.gammaTraceNoise_map_normalized_eval
#print axioms OrbitalBeta.Foundations.integral_normalizedGammaCoordinate
#print axioms OrbitalBeta.Foundations.gammaCoefficientTrace
#print axioms OrbitalBeta.Foundations.measurable_gammaCoefficientTrace
#print axioms OrbitalBeta.Foundations.memLp_two_gammaCoefficientTrace
#print axioms OrbitalBeta.Foundations.integral_gammaCoefficientTrace
#print axioms OrbitalBeta.Foundations.integral_gammaCoefficientTrace_centered_sq
#print axioms OrbitalBeta.Foundations.integral_gammaCoefficientTrace_sq
#print axioms OrbitalBeta.Foundations.gammaCoefficientTrace_sub
#print axioms OrbitalBeta.Foundations.norm_charFun_gammaCoefficientTrace_sub_le
#print axioms OrbitalBeta.Foundations.charFun_gammaIndexedTrace_eq_prod
#print axioms OrbitalBeta.Foundations.charFun_gammaIndexedTrace
#print axioms OrbitalBeta.Foundations.charFun_gammaCoefficientTrace
#print axioms OrbitalBeta.Foundations.charFun_unnormalizedGammaTrace_row
#print axioms OrbitalBeta.Foundations.signedRowGammaCoefficients
#print axioms OrbitalBeta.Foundations.sum_fin_zero_padded
#print axioms OrbitalBeta.Foundations.sum_rowPositiveAt_sub_rowNegativeAt
#print axioms OrbitalBeta.Foundations.sum_signedRowGammaCoefficients
#print axioms OrbitalBeta.Foundations.prod_fin_one_padded
#print axioms OrbitalBeta.Foundations.prod_gammaFactor_signedRowGammaCoefficients
#print axioms OrbitalBeta.Foundations.charFun_signedRowGammaCoefficients
#print axioms OrbitalBeta.Foundations.gammaCoefficientTrace_signedRow_law
#print axioms OrbitalBeta.Foundations.rowPositiveAt
#print axioms OrbitalBeta.Foundations.rowNegativeAt
#print axioms OrbitalBeta.Foundations.rowPositiveAt_nonneg
#print axioms OrbitalBeta.Foundations.rowNegativeAt_nonneg
#print axioms OrbitalBeta.Foundations.rowPositiveAt_le_of_interlaces
#print axioms OrbitalBeta.Foundations.rowNegativeAt_le_of_interlaces
#print axioms OrbitalBeta.Foundations.sum_rowParts_sq
#print axioms OrbitalBeta.Foundations.sum_rowParts_sq_padded
#print axioms OrbitalBeta.Foundations.interlaces_signedParts_sq_distance_le
#print axioms OrbitalBeta.Foundations.interlaces_square_sum_le
#print axioms OrbitalBeta.Foundations.rowPositiveAt_antitone
#print axioms OrbitalBeta.Foundations.rowNegativeAt_antitone
#print axioms OrbitalBeta.Foundations.zeroPaddedRow
#print axioms OrbitalBeta.Foundations.zeroPaddedRow_positivePart
#print axioms OrbitalBeta.Foundations.zeroPaddedRow_negativePart
#print axioms OrbitalBeta.Foundations.sum_zeroPaddedRow_sq
#print axioms OrbitalBeta.Foundations.interlaces_zeroPaddedRow_sq_distance_le
#print axioms OrbitalBeta.Foundations.lastTwoDiagonalIntegrand
#print axioms OrbitalBeta.Foundations.lastTwoDiagonalFourier
#print axioms OrbitalBeta.Foundations.measurable_lastTwoDiagonalIntegrand
#print axioms OrbitalBeta.Foundations.norm_lastTwoDiagonalIntegrand
#print axioms OrbitalBeta.Foundations.integrable_lastTwoDiagonalIntegrand
#print axioms OrbitalBeta.Foundations.lastTwoDiagonalFourier_eq_integral
#print axioms OrbitalBeta.Foundations.norm_lostTraceCharacteristicExponential
#print axioms OrbitalBeta.Foundations.measurable_lostTraceCharacteristicExponential
#print axioms OrbitalBeta.Foundations.integrable_lostTraceCharacteristicExponential
#print axioms OrbitalBeta.Foundations.integral_lostTraceCharacteristicExponential
#print axioms OrbitalBeta.Foundations.integrable_lastTwo_conditionalCharacteristic
#print axioms OrbitalBeta.Foundations.integrable_finiteTraceCharacteristic_error
#print axioms OrbitalBeta.Foundations.norm_lastTwoDiagonalFourier_sub_product_le
#print axioms OrbitalBeta.Foundations.ordinaryExponentialCoefficient
#print axioms OrbitalBeta.Foundations.polynomialPairingImage
#print axioms OrbitalBeta.Foundations.orbitalMomentDualPolynomial
#print axioms OrbitalBeta.Foundations.eval_polynomialPairingImage
#print axioms OrbitalBeta.Foundations.eval_map_ordinaryExponentialCoefficient
#print axioms OrbitalBeta.Foundations.eval_orbitalMomentDualPolynomial
#print axioms OrbitalBeta.Foundations.integrable_eval_prefixDiagonalVector
#print axioms OrbitalBeta.Foundations.orbitalCoefficientMomentPolynomial
#print axioms OrbitalBeta.Foundations.eval_orbitalCoefficientMomentPolynomial
#print axioms OrbitalBeta.Foundations.coeff_orbitalCoefficientMomentPolynomial
#print axioms OrbitalBeta.Foundations.orbitalCoefficientMomentPolynomial_ordinaryExponentialCoefficient
#print axioms OrbitalBeta.Foundations.integral_ordinaryExponentialCoefficient_coeff
#print axioms OrbitalBeta.Foundations.integrable_orbitalMomentDualPolynomial
#print axioms OrbitalBeta.Foundations.integral_eval_polynomialPairingImage
#print axioms OrbitalBeta.Foundations.integral_orbitalMomentDualPolynomial
#print axioms OrbitalBeta.Foundations.symmetricDunklLineSeries
#print axioms OrbitalBeta.Foundations.hasFPowerSeriesAt_symmetricDunklLine
#print axioms OrbitalBeta.Foundations.symmetricDunklLineSeries_coeff
#print axioms OrbitalBeta.Foundations.integrable_continuous_orbitalBetaPrefix
#print axioms OrbitalBeta.Foundations.integral_diagonal_linearForm_pow_div_factorial
#print axioms OrbitalBeta.Foundations.linearMap_apply_eq_sum_basis
#print axioms OrbitalBeta.Foundations.integral_projection_pow_rowPermutationSum
#print axioms OrbitalBeta.Foundations.measure_eq_of_exponential_norm_symmetric_moments
#print axioms OrbitalBeta.Foundations.rowPermutationSum
#print axioms OrbitalBeta.Foundations.measurable_permutedRow
#print axioms OrbitalBeta.Foundations.norm_comp_perm
#print axioms OrbitalBeta.Foundations.integrable_exp_norm_rowPermutationSum
#print axioms OrbitalBeta.Foundations.rawRowCoefficients_comp_perm
#print axioms OrbitalBeta.Foundations.rawRowCoefficients_row
#print axioms OrbitalBeta.Foundations.map_rawRowCoefficients_rowPermutationSum
#print axioms OrbitalBeta.Foundations.rowPermutationSum_injective
#print axioms OrbitalBeta.Foundations.symmetricLinearPower
#print axioms OrbitalBeta.Foundations.symmetricLinearPower_isSymmetric
#print axioms OrbitalBeta.Foundations.symmetricLinearPower_isHomogeneous
#print axioms OrbitalBeta.Foundations.eval_symmetricLinearPower
#print axioms OrbitalBeta.Foundations.normalizedSignedPartsDistanceSq
#print axioms OrbitalBeta.Foundations.normalizedSignedPartsDistanceSq_nonneg
#print axioms OrbitalBeta.Foundations.normalized_coordinate_sq_le
#print axioms OrbitalBeta.Foundations.normalizedSignedPartsDistanceSq_le
#print axioms OrbitalBeta.Foundations.normalizedSignedPartsDistanceSq_le_upper
#print axioms OrbitalBeta.Foundations.measurable_rowPositiveAt
#print axioms OrbitalBeta.Foundations.measurable_rowNegativeAt
#print axioms OrbitalBeta.Foundations.measurable_normalizedSignedPartsDistanceSq
#print axioms OrbitalBeta.Foundations.integrable_normalizedSignedPartsDistanceSq_weightedRootKernel
#print axioms OrbitalBeta.Foundations.integral_normalizedSignedPartsDistanceSq_weightedRootKernel_le
#print axioms OrbitalBeta.Foundations.integral_finiteTraceSecondMoment_weightedRootKernel
#print axioms OrbitalBeta.Foundations.integrable_finiteTraceSecondMoment_weightedRootKernel
#print axioms OrbitalBeta.Foundations.integrable_normalizedMeanError_sq_weightedRootKernel
#print axioms OrbitalBeta.Foundations.integral_normalizedMeanError_sq_weightedRootKernel
#print axioms OrbitalBeta.Foundations.variance_weightedTrace_le_normalizedSquareMass
#print axioms OrbitalBeta.Foundations.integral_normalizedMeanError_sq_weightedRootKernel_le
#print axioms OrbitalBeta.Foundations.two_mul_coeff_rowPolynomial_sub_two
#print axioms OrbitalBeta.Foundations.rowSquareSum_sub_eq_weighted
#print axioms OrbitalBeta.Foundations.weightedRoot_square_trace
#print axioms OrbitalBeta.Foundations.weightedRoot_square_gap_nonneg
#print axioms OrbitalBeta.Foundations.weightedRoot_square_gap_le
#print axioms OrbitalBeta.Foundations.weightedRoot_zeroPaddedRow_sq_distance_le
#print axioms OrbitalBeta.Foundations.measurable_rowSquareSum
#print axioms OrbitalBeta.Foundations.measurable_weightedSquareGap
#print axioms OrbitalBeta.Foundations.weightedRootKernel_map_squareGap
#print axioms OrbitalBeta.Foundations.integrable_squareGap_weightedRootKernel
#print axioms OrbitalBeta.Foundations.integrable_rowSquareSum_weightedRootKernel
#print axioms OrbitalBeta.Foundations.integral_squareGap_weightedRootKernel_nonneg
#print axioms OrbitalBeta.Foundations.integral_squareGap_weightedRootKernel
#print axioms OrbitalBeta.Foundations.integral_squareGap_weightedRootKernel_le
#print axioms OrbitalBeta.Foundations.integral_squareGap_dixonAnderson_le
#print axioms OrbitalBeta.Foundations.integrable_squareGap_dixonAnderson
