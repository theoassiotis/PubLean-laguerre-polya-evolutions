import GLNSpde.Entire.GLResidualLimitConvergence
import GLNSpde.Finite.MatrixGLBrownian
import ISDE.Characteristic.CanonicalResidualDrivers
import MatrixBougerol.BrownianCharacterizationAssembly

/-! Brownian reconstruction for Proposition 2.20 of arXiv:2605.06429v1.
The enhanced residual enters the pinned ISDE reconstruction at parameter `-θ`.
The zero surplus at positive times gives the projected GL drift. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace GLNSpde

open Draft

/-- The pinned joint vector increment condition implies the receiving whole-future
filtration condition, on the original filtered probability space. -/
private theorem isBrownianFamily_of_isdeBrownianDrivers {Ω I : Type} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (F : Filtration Time m)
    (B : I → Ω → Path ℝ) (hB : ISDE.BrownianDrivers P F B) :
    isBrownianFamily P F B := by
  obtain ⟨hAdapted, hMeas, hZero, hIndep, hInc⟩ := hB
  apply isBrownianFamily_of_raw F B hMeas hIndep _ hAdapted
    (fun s t hst => (hInc s t hst).2)
  intro i
  refine ⟨HasIndepIncrements.isPreBrownianReal_of_hasLaw ?_ ?_, ?_⟩
  · intro t
    have hIncLaw : HasLaw (fun p => B i p t - B i p 0) (gaussianReal 0 t) P := by
      refine ⟨(((hAdapted i t).mono (F.le t) le_rfl).sub
        ((hAdapted i 0).mono (F.le 0) le_rfl)).aemeasurable, ?_⟩
      simpa only [tsub_zero] using (hInc 0 t zero_le).1 i
    exact hIncLaw.congr (hZero.mono fun _ hp => by simp only [hp i, sub_zero])
  · apply MatrixBougerol.BrownianCharacterizationAssembly.hasIndepIncrements_of_indep_past F
      (fun t p => B i p t) (fun t => (hAdapted i t).stronglyMeasurable)
    intro s t hst
    apply indep_of_indep_of_le_left (hInc s t hst).2
    exact MeasurableSpace.comap_le_comap_of_eq_comp
      (fun x : I → ℝ => x i) (measurable_pi_apply i) rfl
  · exact Eventually.of_forall fun p => (B i p).continuous

private theorem glParticleDrift_positiveStateOfISDEOmega (θ : ℝ) (a : ISDE.OmegaPlus) (i : ℕ) :
    glParticleDrift θ (positiveStateOfISDEOmega a) i =
      ISDE.infiniteDrift (-θ) i (ISDE.particles a) := by
  simp only [glParticleDrift, ISDE.infiniteDrift, ISDE.interaction, neg_div, neg_neg]
  rfl

private theorem glMassTimeIntegral_eq_zero (p : ISDE.Path ISDE.OmegaPlus)
    (hMass : ∀ t > 0, ISDE.MassIsExact (p t)) (t : Time) :
    ISDE.massTimeIntegral (fun s => ISDE.excessParticleMass (p s)) t = 0 := by
  rw [ISDE.massTimeIntegral, intervalIntegral.integral_of_le t.coe_nonneg]
  calc
    _ = ∫ _ in Ioc (0 : ℝ) (t : ℝ), (0 : ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      exact sub_eq_zero.mpr (hMass r.toNNReal (Real.toNNReal_pos.mpr hr.1)).symm
    _ = 0 := integral_zero _ _

/-- The joint local residual characteristics and exact positive-time mass identify
the weak particle ISDE of Proposition 2.20 for the actual GL path law. -/
theorem glParticleISDE_of_localResiduals_and_exactMass (θ : ℝ) (v : UpsilonPlus)
    (hv : strictPositive v.1.1)
    (hLocal : ∀ K, ISDE.HasLocalResidualMartingales (-θ) K
      (positiveISDEPathLaw (glBoundaryPathFamily θ v)).toMeasure)
    (hMass : ∀ᵐ p ∂(positiveISDEPathLaw (glBoundaryPathFamily θ v)).toMeasure,
      ∀ t > 0, ISDE.MassIsExact (p t)) :
    solvesSDE (glBoundaryPathFamily θ v) (fun u => u.1.1) (fun u => u.1.1)
      (glParticleDrift θ) := by
  let μ := glBoundaryPathFamily θ v
  let P := positiveISDEPathLaw μ
  let a := positiveISDEOmega v
  let F := ISDE.augmentedPathFiltration P.toMeasure
  have h₀ := ae_glBoundaryISDELaw_initial θ v
  have hStrict := ae_glBoundaryISDELaw_strict θ v hv
  obtain ⟨B, hB, hIto⟩ :=
    ISDE.hasResidualBrownianRepresentation_of_localResiduals P a hv h₀ hStrict hLocal
  have hAdapted : StronglyAdapted F (fun t (p : Path ISDE.OmegaPlus) => p t) :=
    MatrixBougerol.RelativeNullAugmentation.stronglyAdapted_mono P.toMeasure ISDE.pathFiltration _
      (Filtration.stronglyAdapted_natural
        (fun t => (ContinuousMap.measurable_eval t).stronglyMeasurable))
  have hX (t : Time) : Measurable[F t]
      (fun p : Path ISDE.OmegaPlus => positiveISDEPathHomeomorph.symm p t) :=
    (positiveISDEOmegaHomeomorph.symm.continuous.comp_stronglyMeasurable (hAdapted t)).measurable
  refine ⟨Path ISDE.OmegaPlus, inferInstance, P, F, positiveISDEPathHomeomorph.symm, B,
    positiveISDEPathHomeomorph.symm.measurable, ?_, ?_, ?_,
    isBrownianFamily_of_isdeBrownianDrivers F B hB, ?_, ?_⟩
  · exact congrArg ProbabilityMeasure.toMeasure (riderValkoEnhancedPathLaw_inverse μ)
  · intro t
    rw [← BorelSpace.measurable_eq (α := UpsilonPlus)]
    exact hX t
  · intro i t
    exact ((continuous_apply i).comp
      (continuous_fst.comp continuous_subtype_val)).measurable.comp (hX t)
  · filter_upwards [hStrict] with p hp i t
    simpa only [positiveISDEPathHomeomorph_symm_apply, glParticleDrift_positiveStateOfISDEOmega]
      using ISDE.intervalIntegrable_infiniteDrift_of_strict_path (-θ) i p hp 0 (t : ℝ)
  · intro i t
    apply TendstoInMeasure.congr (fun _ => EventuallyEq.rfl) _ (hIto i t)
    filter_upwards [hStrict, hMass] with p hp hm
    have hdrift := ISDE.massTimeIntegral_enhancedParticleDrift_eq_infiniteDrift
      (-θ) i p hp t (glMassTimeIntegral_eq_zero p hm t)
    simpa only [ISDE.enhancedParticleResidual, timeIntegral, ISDE.massTimeIntegral,
      positiveISDEPathHomeomorph_symm_apply, glParticleDrift_positiveStateOfISDEOmega]
      using! congrArg (fun d => (ISDE.particles (p t)).val i - (ISDE.particles (p 0)).val i - d) hdrift

end GLNSpde
