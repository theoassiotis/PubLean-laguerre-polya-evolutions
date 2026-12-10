import GLNSpdeISDE

open GLNSpde GLNSpde.Draft Filter MeasureTheory ProbabilityTheory
open scoped Topology

example (θ : ℝ) :
    ∃! X : PathFamily UpsilonPlus, isFellerDiffusion X ∧
      glEnhancedPathLimit (fun _ => closedGLFiniteLaw θ) X :=
  proposition24_proved θ

example (θ : ℝ) (hθ : θ < 0) :
    ∃ μ : ProbabilityMeasure LPPlus, isConstantOneLaw μ ∧
      ∀ v, Tendsto (evaluationLaw (positiveCanonicalPathLaw (glBoundaryPathFamily θ v))) atTop (𝓝 μ) :=
  glBoundaryEntireLaw_tendsto_constantOne θ hθ

example (θ : ℝ) (v : UpsilonPlus) (hv : strictPositive v.val.1) :
    ∀ᵐ p ∂(glBoundaryPathFamily θ v : Measure (Path UpsilonPlus)),
      ∀ t : Time, strictPositive (p t).val.1 :=
  proposition25_strict θ v hv

example (θ : ℝ) (v : UpsilonPlus) (hv : strictPositive v.val.1) :
    solvesSDE (glBoundaryPathFamily θ v) (fun u => u.val.1) (fun u => u.val.1)
      (fun u i => θ / 2 * u.val.1 i +
        ∑' j, if j = i then 0 else u.val.1 i * u.val.1 j / (u.val.1 i - u.val.1 j)) :=
  proposition220_proved_contours θ v hv

example (s : ℂ) (a : (n : ℕ) → W (n+1)) (v : Upsilon)
    (ha : Tendsto (fun n => finiteSignedState (a n)) atTop (𝓝 v)) :
    Tendsto (fun n => finiteSignedEnhancedLaw (huaPickrellISDEFinitePointLaw s n (a n)))
      atTop (𝓝 (huaPickrellISDEEnhancedPointLaw s v)) :=
  tendsto_huaPickrellISDEEnhancedPointPaths s a v ha

example (s : ℂ) (v : Upsilon) :
    startsAt (huaPickrellISDEEntirePointLaw s v) (signedCanonicalHomeomorph v) ∧
      solvesSPDE Subtype.val (huaPickrellISDEEntirePointLaw s v) (hpDrift s) 2 :=
  ⟨huaPickrellISDEEntirePointLaw_startsAt s v, huaPickrellISDEEntirePointLaw_solvesSPDE s v⟩

example (s : ℂ) :
    entirePathLimit Subtype.val (fun x => x.1) (huaPickrellISDEFinitePointLaw s)
      (huaPickrellISDEEntireFamily s) ∧
    ∃ K : Time → Kernel (LP (1/2)) (LP (1/2)), (∀ t, IsMarkovKernel (K t)) ∧
      ∀ f, startsAt (huaPickrellISDEEntireFamily s f) f ∧
        isMarkovLaw K (huaPickrellISDEEntireFamily s f) ∧
        solvesSPDE Subtype.val (huaPickrellISDEEntireFamily s f) (hpDrift s) 2 :=
  huaPickrellISDEEntireFamily_dynamics s

example (ν : ℝ) (v : UpsilonPlus) (a : (n : ℕ) → WPlus (n+1))
    (ha : Tendsto (fun n => finiteGLPolynomial (n+1) (a n)) atTop
      (𝓝 (positiveCanonicalHomeomorph v))) :
    Tendsto (fun n => finiteGLPolynomialLaw (riderValkoISDEFiniteLaw ν (a n))) atTop
      (𝓝 (riderValkoISDEEntirePointLaw ν v)) :=
  tendsto_riderValkoISDEFinitePolynomials_of_initialPolynomial ν v a ha

example (ν : ℝ) (v : UpsilonPlus) :
    solvesSPDE Subtype.val (riderValkoISDEEntirePointLaw ν v) (rvDrift ν) 1 :=
  riderValkoISDEEntirePointLaw_solvesSPDE ν v

example (s : ℂ) : theorem16Cauchy s (1 / 2) (huaPickrellKernelFromOrbital s.re) :=
  theorem16Cauchy_proved s

example (θ : ℝ) (n : ℕ) :
    ISDE.IsGeneratorCore (glFiniteISDESemigroup_isFeller θ n).operator
      (ISDE.Finite.finiteSymmetricCoreTests (n+1)) :=
  glFiniteISDESemigroup_isGeneratorCore_symmetric θ n

example (ν : ℝ) :
    specifiesFiniteLaws (fun x => x.val) (fun x => rvFiniteDrift ν x.val) (fun x => x.val)
      (fun _ a => riderValkoISDEFiniteLaw ν a) :=
  riderValkoISDEFiniteLaw_specifiesFiniteLaws ν

example (θ : ℝ) : theorem14 θ := theorem14_proved θ

example (θ : ℝ) (v : UpsilonPlus) (hv : strictPositive v.val.1) :
    exponentialBrownianGibbs (glBoundaryPathFamily θ v) :=
  proposition216_exponentialBrownianGibbs θ v hv

example (ν : ℝ) : theorem16RiderValko ν (ISDE.inverseBesselKernel ν) :=
  theorem16RiderValko_nativeScaleFour ν

example (ν : ℝ) (s : ℂ) :
    theorem16RiderValko ν (inverseBesselKernelPhysical ν) ∧
      theorem16Cauchy s (1 / 2) (huaPickrellKernelFromOrbital s.re) :=
  theorem16_proved ν s

example (ν : ℝ) (hν : -1 < ν) :
    ¬ RiderValkoISDEEquilibriumKernelBridge ν hν (inverseBesselKernelFromISDE ν) :=
  riderValkoISDEEquilibriumKernelBridge_scaleEight_false ν hν

example (ν : ℝ) (hν : -1 < ν) (s : ℂ) : ¬ theorem16Proposed ν s :=
  theorem16Proposed_scaleEight_false ν hν s

example (s : ℂ) (h : ∀ f, assumption17 (huaPickrellISDEEntireFamily s f) →
      huaPickrellReciprocalPreExcessWeakEquation s (huaPickrellISDEEntireFamily s f)) :
    proposition18OnCauchyLimit s :=
  proposition18OnCauchyLimit_of_preExcessCanonical s h

example (s : ℂ) : proposition18OnCauchyLimit s := proposition18_proved s

example (s : ℂ) (μ : PathLaw (LP (1 / 2))) (hAss : assumption17 μ)
    (M : HPJetPath → Path Entire) (hM : isSPDEMartingale Subtype.val μ (hpDrift s) 2 M) :
    (∀ᵐ p ∂μ.toMeasure, ∀ t,
      gammaHP (p t).1 = gammaHP (p 0).1 - (deriv (M p t).1 0).re +
        timeIntegral (fun r => 2 * (s.im - s.re * gammaHP (p r).1)) t) ∧
    ∃ ν : PathLaw (HpJointState (1 / 2)),
      graphLaw (fun p q => ∃ roots, obeysAssumption17 p roots ∧
        ∀ t, (q t).1 = p t ∧ ∀ i, (q t).2 i = (roots t i)⁻¹) μ ν ∧
      solvesSDE ν Prod.snd (fun v i => Real.sqrt 2 * v.2 i)
        (fun v i => -2 * (s.re + 1) * v.2 i +
          2 * (∑' j, if j = i then 0 else (v.2 j) ^ 2 / (v.2 i - v.2 j)) +
          2 * gammaHP v.1.1) :=
  proposition18_proved_contours s μ hAss M hM

#print axioms ISDE.isTightMeasureSet_embeddedFinitePaths_of_semigroupApproximation
#print axioms GLNSpde.glPositiveISDEProbabilityBoundary
#print axioms GLNSpde.glISDEUniformSemigroupApproximation
#print axioms GLNSpde.glFiniteEnhancedPathTight_proved
#print axioms GLNSpde.proposition24_proved
#print axioms GLNSpde.proposition218_proved
#print axioms GLNSpde.glBoundaryEntireLaw_tendsto_constantOne
#print axioms GLNSpde.closedGLFiniteLaw_barrier_maximal
#print axioms GLNSpde.glStrictFormalGenerator_crossGap_nonpos
#print axioms GLNSpde.glFiniteCrossGapMaximal_proved
#print axioms GLNSpde.proposition25_strict
#print axioms GLNSpde.theorem14_of_particleSDE_and_gibbs
#print axioms GLNSpde.tendsto_glBoundaryPositiveLogWindowLaw
#print axioms GLNSpde.glGibbsStrictAvoidance_iff
#print axioms GLNSpde.positiveLogWindow_mem_avoiding
#print axioms GLNSpde.huaPickrellISDEFinitePointLaw_solvesSDE
#print axioms GLNSpde.tendsto_huaPickrellISDEEnhancedPaths_of_initial_laws
#print axioms GLNSpde.huaPickrellISDEEntirePointLaw_graph
#print axioms GLNSpde.huaPickrellISDEEntirePointLaw_solvesSPDE
#print axioms GLNSpde.huaPickrellISDEEntireFamily_dynamics
#print axioms GLNSpde.huaPickrellISDEFinitePointLaw_interior
#print axioms GLNSpde.huaPickrellISDEFinitePointLaw_specifiesFiniteLaws
#print axioms GLNSpde.tendsto_huaPickrellISDEEntireEquilibrium
#print axioms GLNSpde.theorem16Cauchy_of_equilibriumIdentification
#print axioms GLNSpde.riderValkoISDEFiniteLaw_solvesSDE
#print axioms GLNSpde.tendsto_riderValkoISDEFinitePolynomials_of_initialPolynomial
#print axioms GLNSpde.riderValkoISDEEntirePointLaw_solvesSPDE
#print axioms GLNSpde.riderValkoISDEEntireFamily_dynamics
#print axioms GLNSpde.riderValkoISDEFiniteLaw_interior
#print axioms GLNSpde.tendsto_riderValkoISDEEntireEquilibrium
#print axioms GLNSpde.brownianBridge_pair_tangency_null
#print axioms GLNSpde.bridges_tangencyFree_ae
#print axioms GLNSpde.tendsto_bridgeStrictAvoidance_integral
#print axioms GLNSpde.tendsto_condBridgeStrictAvoidance_integral
#print axioms GLNSpde.brownianBridgeResidual_smallBall_pos
#print axioms GLNSpde.theorem16Cauchy_proved
#print axioms GLNSpde.glBoundaryGibbsAvoidance_ne_zero_ae
#print axioms GLNSpde.proposition21_symmetricGeneratorCore
#print axioms GLNSpde.riderValkoISDEFiniteLaw_specifiesFiniteLaws
#print axioms GLNSpde.theorem16RiderValko_of_equilibriumKernelBridge
#print axioms GLNSpde.proposition216_exponentialBrownianGibbs
#print axioms GLNSpde.proposition220_proved
#print axioms GLNSpde.theorem14_proved
#print axioms GLNSpde.glBoundaryEntirePath_ae_tendstoUniformlyOn_constantOne
#print axioms GLNSpde.proposition219_proved
#print axioms GLNSpde.analyticOnNhd_glLogResidual
#print axioms GLNSpde.huaPickrell_gammaEquation_of_isSPDEMartingale
#print axioms GLNSpde.huaPickrellReciprocalGraphLaw
#print axioms GLNSpde.huaPickrellEntire_logDerivative
#print axioms GLNSpde.circleIntegral_sq_mul_logDeriv_sq_of_simpleRoot
#print axioms GLNSpde.exists_huaPickrellZeroWindows
#print axioms GLNSpde.huaPickrell_regularLogDerivative_of_simpleParticle
#print axioms GLNSpde.huaPickrell_reciprocalDrift_eq_contour
#print axioms GLNSpde.martingale_circleIntegral_mul_sub_doubleCircleIntegral_of_bounded
#print axioms GLNSpde.hpNormalizedDoubleCircleNoiseBracket
#print axioms GLNSpde.huaPickrellISDEEntireFamily_unique
#print axioms GLNSpde.proposition18_of_huaPickrellReciprocalPreExcessWeakEquation
#print axioms GLNSpde.proposition18OnCauchyLimit_of_preExcessCanonical
#print axioms GLNSpde.exists_hpBrownianFamily_of_stoppedReciprocalWindows
#print axioms GLNSpde.huaPickrellReciprocalPreExcessWeakEquation_of_localTests
#print axioms GLNSpde.hpFinite_scaledDrift_eq_regularLogDerivative
#print axioms GLNSpde.finiteSignedPolynomialLaw_stoppedMarkedTests
#print axioms GLNSpde.hpRawPastTests_of_weakLim
#print axioms GLNSpde.huaPickrellCanonical_preExcessWeakEquation
#print axioms GLNSpde.proposition18_proved
#print axioms GLNSpde.theorem16RiderValko_nativeScaleFour
#print axioms GLNSpde.inverseBesselKernelPhysical_eq_native
#print axioms GLNSpde.theorem16_proved
#print axioms GLNSpde.riderValkoISDEEquilibriumKernelBridge_scaleEight_false
#print axioms GLNSpde.theorem16RiderValko_scaleEight_false
#print axioms GLNSpde.theorem16Proposed_scaleEight_false

noncomputable section
open Metric Complex

example (v : UpsilonPlus) (hv : strictPositive v.val.1) (i : ℕ) (c : ℂ) (r : ℝ)
    (hi : (glReciprocalZero v i : ℂ) ∈ ball c r)
    (hOther : ∀ k ≠ i, (glReciprocalZero v k : ℂ) ∉ closedBall c r) :
    ((2 * (Real.pi : ℂ) * I)⁻¹)^2 *
      (∮ z in C(c,r), ∮ w in C(c,r),
        z * w * glLogCovariationDensity (positiveCanonicalHomeomorph v).val z w) =
      (glReciprocalZero v i : ℂ)^2 := by
  simpa only [eq_self, ite_true] using glPositiveNormalizedDoubleCircleNoiseBracket v hv i i hi hi hOther hOther

example (f : LP (1/2)) (roots : ZeroIndex → ℝ) (h : labelsSignedZeros f.val roots)
    (i : ZeroIndex) (c : ℂ) (r : ℝ) (hi : (roots i : ℂ) ∈ ball c r)
    (hOther : ∀ k ≠ i, (roots k : ℂ) ∉ closedBall c r) :
    ((2 * (Real.pi : ℂ) * I)⁻¹)^2 *
      (∮ z in C(c,r), ∮ w in C(c,r), z * w * hpLogarithmicNoiseBracketDensity f z w) =
      2 * (roots i : ℂ)^2 := by
  simpa only [eq_self, ite_true] using hpNormalizedDoubleCircleNoiseBracket f roots h i i hi hi hOther hOther

#print axioms GLNSpde.martingale_vectorItoResidual_product_compensated
#print axioms GLNSpde.martingale_stoppedIncrement_product_compensated
#print axioms GLNSpde.hpSPDE_logWindow_martingaleVersions
#print axioms GLNSpde.hpSPDE_compactFixedContour_zeroStoppedTests
#print axioms GLNSpde.hpSPDE_compactContourWindow_zeroStoppedTests
#print axioms GLNSpde.hpSPDE_pairCatalogueWindow_zeroStoppedTests
#print axioms GLNSpde.exists_hpFixedContourRootTests_continuousVersions
#print axioms GLNSpde.exists_martingale_huaPickrellCompensatedWindowIncrement
#print axioms GLNSpde.hpFixedContourReciprocal_martingaleVersions
#print axioms GLNSpde.glFixedContour_zeroStoppedTests_of_nonreal_versions
#print axioms GLNSpde.isLocalMartingale_of_huaPickrellContourIncrementAgreementThroughIndexed_of_le_filtration
#print axioms GLNSpde.isLocalMartingale_pair_of_contourWindows
#print axioms GLNSpde.exists_huaPickrellZeroLocalTests_of_SPDE
#print axioms GLNSpde.huaPickrellReciprocalPreExcessWeakEquation_of_SPDE_contours
#print axioms GLNSpde.proposition18_proved_contours
#print axioms GLNSpde.glPositiveCatalogueWindow_zeroStoppedTests
#print axioms GLNSpde.exists_glPositiveZeroLocalTests_of_contours
#print axioms GLNSpde.local_reciprocalTests_of_continuousZeroModels
#print axioms GLNSpde.exists_glEnhancedParticleLocalTests_of_zeroLocalTests
#print axioms GLNSpde.glBoundaryISDELaw_hasLocalResidualMartingales_of_entireLocalResiduals
#print axioms GLNSpde.proposition220_proved_contours
