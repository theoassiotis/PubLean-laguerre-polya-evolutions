module

import GLNSpde
import GLNSpde.Finite.MatrixGLQuarterItoLocal

open GLNSpde.Draft Filter MeasureTheory ProbabilityTheory

open scoped NNReal Topology

example : ℝ → Prop := theorem14
example : ℝ → ℂ → Prop := theorem16Printed
example : ℝ → ℂ → Prop := theorem16Proposed
example : ℝ → ℂ → Prop := theorem16
example : ℂ → Prop := proposition18OnCauchyLimit
example : ℝ → Prop := proposition217
example (θ : ℝ) : proposition217 θ := GLNSpde.proposition217_proved θ
example (θ : ℝ) : finiteGLMatrixIdentification θ (fun _ => GLNSpde.closedGLFiniteLaw θ) :=
  GLNSpde.finiteGLMatrixIdentification_proved θ
#print axioms GLNSpde.finiteGLMatrixIdentification_proved
#print axioms GLNSpde.matrixQuarterIto_eq
example : finiteGLDriftIdentity := GLNSpde.finiteGLDriftIdentity_proved
example : finiteGLCovariationIdentity := GLNSpde.finiteGLCovariationIdentity_proved
#check GLNSpde.constructedIndependentLogBrownian_killed_chamberLaw
#check GLNSpde.constructedLogDoobMeasure_terminal
#check GLNSpde.constructedLogDoobMeasure_consistent
#check GLNSpde.glLogParticle_contraction
#print axioms GLNSpde.constructedIndependentLogBrownian_killed_chamberLaw
#print axioms GLNSpde.constructedLogDoobMeasure_terminal
#print axioms GLNSpde.constructedLogDoobMeasure_consistent
#print axioms GLNSpde.glLogParticle_contraction
#check GLNSpde.globalLogDoobLaw_clipped
#check GLNSpde.globalLogDoobLaw_terminal
#check GLNSpde.globalLogDoobLaw_strict
#check GLNSpde.glLogKilledDensity_martingale
#check GLNSpde.glLogDoobGenerator_eq
#check GLNSpde.solvesGLFinite_of_logRealization
#check GLNSpde.finiteGL_zero_tail_absorbing
#print axioms GLNSpde.globalLogDoobLaw_terminal
#print axioms GLNSpde.globalLogDoobLaw_strict
#print axioms GLNSpde.glLogKilledDensity_martingale
#print axioms GLNSpde.glLogDoobGenerator_eq
#print axioms GLNSpde.solvesGLFinite_of_logRealization
#print axioms GLNSpde.finiteGL_zero_tail_absorbing
#check GLNSpde.exists_glMatrix_law
#check GLNSpde.glMatrix_leftGram_ito
#check GLNSpde.solvesGLMatrix_hasGramCovariation
#check GLNSpde.strictPhysicalPathLaw_isMarkov
#check GLNSpde.strictCanonicalPhysicalLaw_solvesSDE
#check GLNSpde.finiteGL_prefixLaw_solvesSDE
#print axioms GLNSpde.exists_glMatrix_law
#print axioms GLNSpde.solvesGLMatrix_hasGramCovariation
#print axioms GLNSpde.strictPhysicalPathLaw_isMarkov
#print axioms GLNSpde.strictCanonicalPhysicalLaw_solvesSDE
#print axioms GLNSpde.finiteGL_prefixLaw_solvesSDE
#check GLNSpde.strictGLFiniteLaw_solvesSDE
#check GLNSpde.strictGLFiniteLaw_terminal
#check GLNSpde.strictGLFinitePolynomialLaw_solvesSPDE
#print axioms GLNSpde.canonicalLogSpectralFiniteIdentity_proved
#print axioms GLNSpde.strictCanonicalLogDriver_isBrownianFamily
#print axioms GLNSpde.strictGLFiniteLaw_solvesSDE
#print axioms GLNSpde.strictGLFinitePolynomialLaw_solvesSPDE
#check GLNSpde.strictCanonicalLogDriver_pathwise_unique
#check GLNSpde.totalCanonicalLogPrefixReadout_causal
#check GLNSpde.continuous_strictLogPathProbability
#check GLNSpde.continuous_strictGLFiniteLaw
#check GLNSpde.strictLogStrongEval_adapted
#check GLNSpde.strictLogStrongEval_equation
#check GLNSpde.strictLogStrongPath_law
#check GLNSpde.squaredSingularValues_iff_leftGram
#check GLNSpde.glSpectral_frame_edge_covariance_contraction
#check GLNSpde.glMatrix_leftGram_smoothIto
#check GLNSpde.glMatrix_leftGram_spectralIto_onPath
#print axioms GLNSpde.strictCanonicalLogDriver_pathwise_unique
#print axioms GLNSpde.totalCanonicalLogPrefixReadout_causal
#print axioms GLNSpde.continuous_strictGLFiniteLaw
#print axioms GLNSpde.strictLogStrongEval_adapted
#print axioms GLNSpde.strictLogStrongEval_equation
#print axioms GLNSpde.strictLogStrongPath_law
#print axioms GLNSpde.squaredSingularValues_iff_leftGram
#print axioms GLNSpde.glSpectral_frame_edge_covariance_contraction
#print axioms GLNSpde.glMatrix_leftGram_spectralIto_onPath
#check GLNSpde.strictLogRowApprox_pathLaw_tendsto
#check GLNSpde.closedPositivePathProbability_start
#check GLNSpde.strictLogRowApprox_positivePathLaw_tendsto
#check GLNSpde.strictPhysicalStrongEval_adapted
#check GLNSpde.strictPhysicalStrongEval_equation
#check GLNSpde.strictPhysicalStrongPath_law
#check GLNSpde.glMatrix_initial_law_characterization
#check GLNSpde.continuous_glMatrix_leftMul_laws
#check GLNSpde.brownianBridgeResidualPath_indep_endpoint
#check GLNSpde.brownianBridgeVectorPath_endpoint_map
#check GLNSpde.zeroTailStrictGLFinitePolynomialLaw_solvesSPDE
#check GLNSpde.exists_finiteGL_law_of_simple_positive_prefix
#print axioms GLNSpde.strictLogRowApprox_pathLaw_tendsto
#print axioms GLNSpde.strictLogRowApprox_positivePathLaw_tendsto
#print axioms GLNSpde.strictPhysicalStrongEval_equation
#print axioms GLNSpde.strictPhysicalStrongPath_law
#print axioms GLNSpde.glMatrix_initial_law_characterization
#print axioms GLNSpde.continuous_glMatrix_leftMul_laws
#print axioms GLNSpde.brownianBridgeVectorPath_endpoint_map
#print axioms GLNSpde.exists_finiteGL_law_of_simple_positive_prefix
#print axioms GLNSpde.zeroTailStrictGLFinitePolynomialLaw_solvesSPDE
#check GLNSpde.strictCanonicalLog_largestPhysical_lower
#check GLNSpde.strictPhysicalTest_tendsto_zero_atInfinity
#print axioms GLNSpde.strictPhysicalTest_tendsto_zero_atInfinity
#check GLNSpde.continuous_positiveFiniteEntryPathLaw
#check GLNSpde.positiveFiniteEntryPathLaw_eq_strict
#check GLNSpde.finiteGL_discountedTailMass_maximal_le
#check GLNSpde.glMatrix_edgeSpectrum_graphLaw
#check GLNSpde.continuous_glMatrix_closedParticleLaw
#check GLNSpde.glMatrix_closedParticleLaw_startsAt
#check GLNSpde.brownianBridgeVectorPath_condDistrib
#check GLNSpde.endpointWeightedBridge_total_condDistrib
#check GLNSpde.glSymmetricGenerator_eq
#check GLNSpde.tsupport_glSymmetricGenerator_subset
#print axioms GLNSpde.continuous_positiveFiniteEntryPathLaw
#print axioms GLNSpde.finiteGL_discountedTailMass_maximal_le
#print axioms GLNSpde.continuous_glMatrix_closedParticleLaw
#print axioms GLNSpde.glMatrix_closedParticleLaw_startsAt
#print axioms GLNSpde.brownianBridgeVectorPath_condDistrib
#print axioms GLNSpde.endpointWeightedBridge_total_condDistrib
#print axioms GLNSpde.glSymmetricGenerator_eq
#print axioms GLNSpde.tsupport_glSymmetricGenerator_subset
#check GLNSpde.positiveFiniteStatePathLaw_markov_continuous
#check GLNSpde.positiveFiniteStatePathLaw_forget
#check GLNSpde.positiveFiniteEntryPathLaw_discountedTailMass_maximal
#check GLNSpde.exists_glMatrix_stationary_rightFactors
#check GLNSpde.constructedLogDoobMeasure_bridge_condDistrib
#check GLNSpde.constructedLogDoobMeasure_bridge_condExp
#print axioms GLNSpde.positiveFiniteStatePathLaw_markov_continuous
#print axioms GLNSpde.positiveFiniteEntryPathLaw_discountedTailMass_maximal
#print axioms GLNSpde.exists_glMatrix_stationary_rightFactors
#print axioms GLNSpde.constructedLogDoobMeasure_bridge_condDistrib
#print axioms GLNSpde.constructedLogDoobMeasure_bridge_condExp
#check GLNSpde.finiteGL_glSymmetricResidual_isLocalMartingale
#check GLNSpde.closedPositivePathProbability_glSymmetricResidual_martingale
#print axioms GLNSpde.finiteGL_glSymmetricResidual_isLocalMartingale
#print axioms GLNSpde.closedPositivePathProbability_glSymmetricResidual_martingale
#check GLNSpde.positiveFiniteStatePathLaw_isMarkov
#check GLNSpde.positiveFiniteTransitionKernel_strict_ambient
#print axioms GLNSpde.positiveFiniteStatePathLaw_isMarkov
#print axioms GLNSpde.positiveFiniteTransitionKernel_strict_ambient
#check GLNSpde.closedLogTransitionKernel_comp
#check GLNSpde.positiveFiniteTransitionKernel_comp
#check GLNSpde.continuous_positiveFiniteAction_joint
#check GLNSpde.closedLogLimitPath_glLogParticleDrift_integrable
#check GLNSpde.closedLogPathProbability_strict_ae_time
#check GLNSpde.positiveFiniteTransitionKernel_strict_ae
#print axioms GLNSpde.positiveFiniteTransitionKernel_comp
#print axioms GLNSpde.continuous_positiveFiniteAction_joint
#print axioms GLNSpde.closedLogLimitPath_glLogParticleDrift_integrable
#print axioms GLNSpde.closedLogPathProbability_strict_ae_time
#print axioms GLNSpde.positiveFiniteTransitionKernel_strict_ae
#check GLNSpde.closedLogLimitPath_equation_on_separated_window
#check GLNSpde.closedLogLimitPath_equation_of_strict_after_zero
#check GLNSpde.closedLogStatePathLaw_restricted_pair
#check GLNSpde.closedLogStatePathLaw_two_future_lintegral
#check GLNSpde.positiveFiniteEntryPathLaw_dynkin
#check GLNSpde.positiveFiniteEntryPathLaw_hasDerivWithinAt_zero
#print axioms GLNSpde.closedLogLimitPath_equation_of_strict_after_zero
#print axioms GLNSpde.closedLogStatePathLaw_restricted_pair
#print axioms GLNSpde.closedLogStatePathLaw_two_future_lintegral
#print axioms GLNSpde.positiveFiniteEntryPathLaw_hasDerivWithinAt_zero
#check GLNSpde.continuous_glFiniteEnhancedRow
#check GLNSpde.positiveFiniteEntryPathLaw_compactContainment
#print axioms GLNSpde.positiveFiniteEntryPathLaw_compactContainment
#check GLNSpde.pathMeasure_ext_of_finset_rectangles
#print axioms GLNSpde.pathMeasure_ext_of_finset_rectangles
example {n : ℕ} (μ : PathLaw (WPlus n)) :
    graphLaw (fun p q => ∀ t z, (q t).1.1 z = reversePolynomial (scaledRow (p t).1) z)
      μ (GLNSpde.finiteGLPolynomialLaw μ) :=
  GLNSpde.finiteGLPolynomialLaw_graph μ
example (θ : ℝ) (n : ℕ) (t : ℝ≥0) :
    GLNSpde.glLogLink n ∘ₖ GLNSpde.glLogDoobKernel θ (n + 1) t =
      GLNSpde.glLogDoobKernel θ n t ∘ₖ GLNSpde.glLogLink n :=
  GLNSpde.glLogKernel_intertwining θ n t
example (θ : ℝ) (n : ℕ) (t : ℝ≥0) :
    GLNSpde.glStrictLink n ∘ₖ GLNSpde.glStrictDoobKernel θ (n + 1) t =
      GLNSpde.glStrictDoobKernel θ n t ∘ₖ GLNSpde.glStrictLink n :=
  GLNSpde.glStrictKernel_intertwining θ n t
example (θ : ℝ) {μ : PathLaw LPPlus} (μN : (n : ℕ) → PathLaw (WPlus n))
    (hSDE : ∀ n, solvesSDE (μN n) (fun x i => x.1 i) (fun x i => x.1 i)
      (fun x i => glFiniteDrift θ x.1 i))
    (hμ : Tendsto (fun n => GLNSpde.finiteGLPolynomialLaw (μN n)) atTop (𝓝 μ)) :
    solvesSPDE Subtype.val μ (glDrift θ) 1 :=
  GLNSpde.glSPDE_of_weakLimit_finiteGLPolynomialLaw θ μN hSDE hμ
noncomputable example : UpsilonPlus ≃ₜ LPPlus := GLNSpde.positiveCanonicalHomeomorph
noncomputable example : Path UpsilonPlus ≃ₜ Path LPPlus := GLNSpde.positiveCanonicalPathHomeomorph
example (θ : ℝ) {finite : FiniteFamily WPlus} {X : PathFamily UpsilonPlus}
    (hfinite : specifiesFiniteLaws (fun x => x.1) (fun x => glFiniteDrift θ x.1)
      (fun x => x.1) finite) (hX : glEnhancedPathLimit finite X) (hFeller : isFellerDiffusion X) :
    ∃ G : UpsilonPlus → PathLaw LPPlus, glEntirePathLimit finite X G ∧
      ∃ K : Time → Kernel LPPlus LPPlus, (∀ t, IsMarkovKernel (K t)) ∧
        ∀ v, isMarkovLaw K (G v) ∧ solvesSPDE Subtype.val (G v) (glDrift θ) 1 :=
  GLNSpde.proposition218_of_glEnhancedPathLimit θ hfinite hX hFeller
example (θ : ℝ) (hθ : θ < 0) {finite : FiniteFamily WPlus} {X : PathFamily UpsilonPlus}
    (hfinite : specifiesFiniteLaws (fun x => x.1) (fun x => glFiniteDrift θ x.1)
      (fun x => x.1) finite) (hX : glEnhancedPathLimit finite X) :
    ∃ μ : ProbabilityMeasure LPPlus, isConstantOneLaw μ ∧
      ∀ v, Tendsto (evaluationLaw (GLNSpde.positiveCanonicalPathLaw (X v))) atTop (𝓝 μ) :=
  GLNSpde.glEntireLaw_tendsto_constantOne θ hθ hfinite hX

#synth BorelSpace UpsilonPlus
#synth BorelSpace (LP (1 / 2))
#synth TopologicalSpace (PathLaw LPPlus)
#synth TopologicalSpace (PathLaw (LP (1 / 2)))
#check @Complex.analyticAt_besselJ

#print axioms theorem14
#print axioms theorem16Printed
#print axioms theorem16Proposed
#print axioms proposition18OnCauchyLimit
#print axioms finiteGLMatrixIdentification
#print axioms finiteGLDriftIdentity
#print axioms finiteGLCovariationIdentity
#print axioms proposition217
#print axioms GLNSpde.finiteGLDriftIdentity_proved
#print axioms GLNSpde.finiteGLCovariationIdentity_proved
#print axioms GLNSpde.finiteGLPolynomialLaw_graph
#print axioms GLNSpde.finiteGLDriftIdentity_of_nonzero_distinct
#print axioms GLNSpde.glFiniteDrift_mul
#print axioms GLNSpde.vectorPartial_reversePolynomial
#print axioms GLNSpde.vectorSecondPartial_reversePolynomial_self
#print axioms GLNSpde.scaledGLSDE_residual
#print axioms GLNSpde.finiteGLPolynomial_ito_fixedTime
#print axioms GLNSpde.proposition217_proved
#print axioms GLNSpde.finiteGLPolynomialLaw_solvesSPDE
#print axioms GLNSpde.finiteGL_nonzero_ties_time_null
#print axioms GLNSpde.zero_occupation_of_scalarIto
#print axioms GLNSpde.isLocalMartingale_map_of_finite_ito
#print axioms GLNSpde.complex_compensatedProduct_ito
#print axioms GLNSpde.continuous_covariationDensity_entire
#print axioms GLNSpde.continuous_entireDeriv
#print axioms GLNSpde.glLognormalDensity_intertwining_scalar
#print axioms GLNSpde.glVandermondeRate_succ_sub
#print axioms GLNSpde.sum_glPowerRate
#print axioms GLNSpde.glFiniteDrift_eq_DoobCorrection
#print axioms GLNSpde.integral_glLogDoobDensity_eq_one
#print axioms GLNSpde.glLogGaussian_intertwining_integrals
#print axioms GLNSpde.glLogDoobKernel_isMarkov
#print axioms GLNSpde.glLogLink_isMarkov
#print axioms GLNSpde.glLogKernel_intertwining
#print axioms GLNSpde.integral_glLogGaussian_det_comp
#print axioms GLNSpde.continuousAt_boundedLevelExit
#print axioms GLNSpde.exists_ae_goodLevel
#print axioms GLNSpde.martingale_stoppedLocal_of_uniformBound
#print axioms GLNSpde.tendsto_integral_of_weak_of_ae_continuousAt
#print axioms GLNSpde.martingale_of_continuous_pathPrefix_tests
#print axioms GLNSpde.isLocalMartingale_of_weakLimit
#print axioms GLNSpde.glSPDE_of_weakLimit_finiteGLPolynomialLaw
#print axioms GLNSpde.continuous_positiveSquareMass
#print axioms GLNSpde.E_positiveOVParameters
#print axioms GLNSpde.positiveCanonicalHomeomorph
#print axioms GLNSpde.positiveCanonicalPathHomeomorph
#print axioms GLNSpde.finiteGLPolynomial_tendsto_iff_enhanced
#print axioms GLNSpde.finiteGLPolynomialLaw_tendsto_of_initialPolynomial
#print axioms GLNSpde.tendsto_positiveApproximation
#print axioms GLNSpde.isMarkovLaw_map_homeomorph
#print axioms GLNSpde.proposition218_of_glEnhancedPathLimit
#print axioms GLNSpde.glLogDoobKernel_comp
#print axioms GLNSpde.glLogDoobDensity_eq_lognormal
#print axioms GLNSpde.sum_glFiniteDrift
#print axioms GLNSpde.scaledGL_trace_residual
#print axioms GLNSpde.discounted_trace_residual
#print axioms GLNSpde.finiteGL_discountedTrace_localMartingale
#print axioms GLNSpde.finiteGL_discountedTrace_maximal
#print axioms GLNSpde.isCompact_positiveMassSublevel
#print axioms GLNSpde.finiteGL_compactContainment
#print axioms GLNSpde.rvFiniteDrift_scaledRow
#print axioms GLNSpde.riderValko_polynomial_immigration
#print axioms GLNSpde.riderValko_finite_polynomial_drift
#print axioms GLNSpde.finiteGL_trace_tail_at_time
#print axioms GLNSpde.glEnhancedTrace_tail
#print axioms GLNSpde.glEnhancedLaw_tendsto_zero
#print axioms GLNSpde.glEntireLaw_tendsto_constantOne
#print axioms GLNSpde.positiveLogChamberHomeomorph
#print axioms GLNSpde.mapKernelEquiv_comp
#print axioms GLNSpde.glStrictKernel_intertwining
#print axioms GLNSpde.glStrictDoobKernel_comp

#print axioms GLNSpde.pathMeasure_ext_of_markov_terminals
#print axioms GLNSpde.pathMeasure_restart
#print axioms GLNSpde.closedLogStatePathLaw_restart
#print axioms GLNSpde.closedLogStatePathLaw_ae_strict_after_zero
#print axioms GLNSpde.closedLogStrongEval_adapted
#print axioms GLNSpde.closedLogStrongEval_equation
#print axioms GLNSpde.solvesGLFinite_of_integrableLogRealization
#print axioms GLNSpde.positiveFiniteEntryPathLaw_solvesSDE
#print axioms GLNSpde.closedGLFiniteLaw_start
#print axioms GLNSpde.closedGLFiniteLaw_solvesSDE
#print axioms GLNSpde.closedGLFinitePolynomialLaw_solvesSPDE
#print axioms GLNSpde.hp_scaled_polynomial_drift
#print axioms GLNSpde.hp_scaled_polynomial_covariation
#print axioms GLNSpde.hp_finite_polynomial_covariation_diagonal

#print axioms GLNSpde.multiplicativeBrownian_integratingFactor
#print axioms GLNSpde.log_of_multiplicativeFactor_on_window
#print axioms GLNSpde.glFinite_pathwise_of_integratingFactor
#print axioms GLNSpde.positiveFiniteEntryPathLaw_unique
#print axioms GLNSpde.closedGLFiniteLaw_unique
#print axioms GLNSpde.closedGLFiniteFamily_specifiesFiniteLaws

#print axioms GLNSpde.finiteHP_ties_time_null
#print axioms GLNSpde.finiteHPPolynomialLaw_entire_martingales
#print axioms GLNSpde.hp_bracketError_path_tendsto_zero
#print axioms GLNSpde.markov_stopping_terminal_measure
#print axioms GLNSpde.isStrongMarkovLaw_of_isMarkovLaw

example (θ : ℝ) (n : ℕ) : isFellerDiffusion (GLNSpde.closedGLFiniteLaw (n := n + 1) θ) :=
  GLNSpde.closedGLFiniteLaw_isFellerDiffusion θ n
example (θ : ℝ) (k : ℕ) (t : Time) :
    GLNSpde.glClosedOrbitalLink k ∘ₖ GLNSpde.closedGLTransitionKernel (n := k + 2) θ t =
      GLNSpde.closedGLTransitionKernel (n := k + 1) θ t ∘ₖ GLNSpde.glClosedOrbitalLink k :=
  GLNSpde.closedGLTransitionKernel_intertwining θ k t
noncomputable example : Upsilon ≃ₜ LP (1 / 2) := GLNSpde.signedCanonicalHomeomorph
noncomputable example : Path Upsilon ≃ₜ Path (LP (1 / 2)) := GLNSpde.signedCanonicalPathHomeomorph

#print axioms GLNSpde.glFiniteDrift_oneSided
#print axioms GLNSpde.finiteGL_sameBrownian_maximal
#print axioms GLNSpde.closedGLBrownianPath_equation
#print axioms GLNSpde.continuous_closedGLFiniteLaw
#print axioms GLNSpde.closedGLFiniteLaw_isStrongMarkov
#print axioms GLNSpde.closedGLFiniteLaw_isFellerDiffusion
#print axioms GLNSpde.closedGLTransitionKernel_intertwining
#print axioms GLNSpde.glHaarCornerLaw_eq_glClosedOrbitalLink
#print axioms GLNSpde.glStrictLink_eq_closedOrbital
#print axioms GLNSpde.signedCanonicalHomeomorph
#print axioms GLNSpde.signedEmbedding_tendsto_iff_compact_polynomial
#print axioms GLNSpde.finiteSignedPolynomialLaw_tendsto_iff_enhanced
#print axioms GLNSpde.exists_spectralChartEigenvalue_derivativesInFrameAt
#print axioms GLNSpde.glMatrix_leftGram_actualSpectralIto_randomTime
#print axioms GLNSpde.glMatrix_leftGram_actualSpectralIto_closedChartExit
#print axioms GLNSpde.spectralChartNoiseCoefficient_rowGram

example (s : ℂ) (μN : (k : ℕ) → PathLaw (W (k + 1)))
    (hSDE : ∀ k, solvesSDE (μN k) (fun x i => x.1 i) (fun x i => hpFiniteDiffusion x.1 i)
      (fun x i => hpFiniteDrift s x.1 i))
    (νN : ℕ → PathLaw Upsilon) (ν : PathLaw Upsilon)
    (hGraph : ∀ k, graphLaw (fun p q => ∀ t, (q t).1 = signedEmbedding (p t).1) (μN k) (νN k))
    (hν : Tendsto νN atTop (𝓝 ν)) :
    solvesSPDE Subtype.val (GLNSpde.signedCanonicalPathLaw ν) (hpDrift s) 2 :=
  GLNSpde.hpSPDE_of_enhanced_signed_path_limit_successor s μN hSDE νN ν hGraph hν

#print axioms GLNSpde.closedGLFiniteLaw_glSymmetricResidual_martingale
#print axioms GLNSpde.closedGLFiniteLaw_dynkin
#print axioms GLNSpde.closedGLTransitionAction_symm_generator
#print axioms GLNSpde.contDiff_glSymmetricGenerator
#print axioms GLNSpde.finiteSignedPolynomialLaw_martingales
#print axioms GLNSpde.hpAugLimit_martingales
#print axioms GLNSpde.hpSPDE_of_enhanced_signed_path_limit_successor

example (ν : ℝ) (μN : (k : ℕ) → PathLaw (WPlus (k + 1)))
    (hSDE : ∀ k, solvesSDE (μN k) (fun x i => x.1 i) (fun x i => x.1 i)
      (fun x i => rvFiniteDrift ν x.1 i))
    (νN : ℕ → PathLaw UpsilonPlus) (μ : PathLaw UpsilonPlus)
    (hGraph : ∀ k, graphLaw (fun p q => ∀ t, (q t).1 = positiveEmbedding (p t).1) (μN k) (νN k))
    (hν : Tendsto νN atTop (𝓝 μ)) :
    solvesSPDE Subtype.val (GLNSpde.positiveCanonicalPathLaw μ) (rvDrift ν) 1 :=
  GLNSpde.rvLimitSPDE_of_enhanced_positive_path_limit_successor ν μN hSDE νN μ hGraph hν

example : GLNSpde.GlPositiveOrbitalClassification := GLNSpde.glPositiveOrbitalClassification_proved

#print axioms GLNSpde.glEnhancedPathLimit_unique
#print axioms GLNSpde.exists_strictGLApproximation
#print axioms GLNSpde.glPositiveOrbitalBoundary_existsUnique
#print axioms GLNSpde.glPositiveOrbitalBoundaryLink_mapsC0
#print axioms GLNSpde.glPositiveEvolution_add
#print axioms GLNSpde.glPositiveProjections_tendsto_iff
#print axioms GLNSpde.glCrossGapLyapunov_le_of_mass
#print axioms GLNSpde.glCrossGapTriple_sum_nonpos
#print axioms GLNSpde.glLogPhysicalDrift_lower_of_relativeGaps
#print axioms GLNSpde.huaPickrell_exists_weakLaw_of_native_trajectory
#print axioms GLNSpde.constructedLogDoobMeasure_interior_block_condExp
#print axioms GLNSpde.constructedInteriorBridgeResidual_reference_window
#print axioms GLNSpde.constructedInteriorBridgeResidual_reference_block
#print axioms GLNSpde.glMatrix_leftGram_actualSpectralSDE_closedChartExit
#print axioms GLNSpde.finiteRVPolynomialLaw_martingales
#print axioms GLNSpde.rvLimitSPDE_of_enhanced_positive_path_limit_successor

example (θ : ℝ) : HuaPickrell.IsFeller (GLNSpde.glPositiveBoundarySemigroup θ) :=
  GLNSpde.glPositiveBoundarySemigroup_isFeller θ
example (θ : ℝ) (t : Time) (a : (n : ℕ) → WPlus (n+1)) (v : UpsilonPlus)
    (ha : Tendsto (fun n => positiveEmbedding (a n).val) atTop (𝓝 v.val)) :
    Tendsto (fun n => GLNSpde.glPositiveFiniteEnhancedTimeLaw θ t (a n)) atTop
      (𝓝 (GLNSpde.glPositiveBoundaryKernel θ t v).toProbabilityMeasure) :=
  GLNSpde.glPositiveFiniteEnhancedTimeLaw_tendsto_kernel θ t a v ha

#print axioms GLNSpde.glPositiveBoundaryKernel_intertwines
#print axioms GLNSpde.glPositiveBoundarySemigroup_isFeller
#print axioms GLNSpde.glPositiveFiniteEnhancedTimeLaw_tendsto_kernel
#print axioms GLNSpde.glEnhancedPathLimit_largest_pos
#print axioms GLNSpde.globalInteriorBridge_block_gibbs_condExp
#print axioms GLNSpde.globalInteriorBridge_reference_block
#print axioms GLNSpde.strictPhysicalEdgeLogPath_law
#print axioms GLNSpde.spectralChart_actual_log_edge_generator
#print axioms GLNSpde.glMatrix_leftGram_actualSpectralSDE_stratumExit

example (s : ℂ) (n : ℕ) (hn : 0 < n) (x : W n) :
    ∃ μ : PathLaw (W n), startsAt μ x ∧
      solvesSDE μ (fun y i => y.1 i) (fun y i => hpFiniteDiffusion y.1 i)
        (fun y i => hpFiniteDrift s y.1 i) :=
  GLNSpde.exists_finiteHP_law n hn s x
example (θ : ℝ) (X : PathFamily UpsilonPlus)
    (hX : glEnhancedPathLimit (fun _ => GLNSpde.closedGLFiniteLaw θ) X) :
    isFellerDiffusion X := GLNSpde.glEnhancedPathLimit_isFellerDiffusion θ hX

#print axioms GLNSpde.glPositiveTransition_uniform_mass
#print axioms GLNSpde.glEnhancedPathLimit_isFellerDiffusion
#print axioms GLNSpde.exists_finiteHP_law
#print axioms GLNSpde.exists_finiteHP_law_with_native_transition
#print axioms GLNSpde.spectralChartStratumExit_eq_horizon_of_stopped_spectral_comparison

example (θ : ℝ) (ht : GLNSpde.glFiniteEnhancedPathTight θ) :
    ∃! X : PathFamily UpsilonPlus, isFellerDiffusion X ∧
      glEnhancedPathLimit (fun _ => GLNSpde.closedGLFiniteLaw θ) X :=
  GLNSpde.glEnhancedPathLimit_existsUnique_of_tight θ ht

#print axioms GLNSpde.positiveGLBoundaryMarkovLaw_unique
#print axioms GLNSpde.glEnhancedPathLimit_existsUnique_of_tight

#print axioms GLNSpde.glFiniteLinkedTest_transition
#print axioms GLNSpde.glFiniteLinkedTest_uniform_mass
#print axioms GLNSpde.glFiniteLinkedTest_generator_uniform
#print axioms GLNSpde.glFiniteLinkedTest_martingale

#print axioms GLNSpde.glPositiveFiniteOrbital_dirichletTrace
#print axioms GLNSpde.glPositiveFiniteOrbital_trace_escape
#print axioms GLNSpde.glFiniteLinkedTest_uniform_C0
