import ISDE.Intertwiners.Boundary
import ISDE.Intertwiners.LawBorel
import ISDE.Intertwiners.OrbitalContinuity

/-! The Borel probability boundary for the full signed orbital graph.
The coherent-law classification and common recovery map are imported from
the pinned Orbital Beta proofs at parameter θ = 1. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction ProbabilityTheory Topology

namespace ISDE

open OrbitalBeta OrbitalBeta.Draft OrbitalBeta.Foundations Approximation

abbrev SignedCoherentFamily :=
  CoherentFamily (E := fun n => Row (n + 1)) (dixonAnderson (.finite thetaOne))

private theorem signed_mix_row (ν : ProbabilityMeasure Omega) (k : ℕ) :
    (unitaryOrbitalBoundary.mix ν : Measure Array).map (fun a => a k) =
      boundaryDACorner k ∘ₘ (ν : Measure Omega) := by
  ext U hU
  rw [Measure.map_apply (measurable_pi_apply k) hU, Measure.bind_apply hU (Kernel.aemeasurable _),
    (unitaryOrbitalBoundary.mixture.2.1 ν).2 _ ((measurable_pi_apply k) hU)]
  apply lintegral_congr
  intro w
  rw [boundaryDACorner_apply, Measure.map_apply (measurable_pi_apply k) hU]

/-- The coherent family of finite signed orbital marginals. -/
noncomputable def signedCoherentFamily (μ : ProbabilityMeasure Omega) : SignedCoherentFamily :=
  ⟨fun k => (boundaryDACorner k ∘ₘ (μ : Measure Omega)).toProbabilityMeasure, by
    intro k
    change dixonAnderson (.finite thetaOne) k ∘ₘ
      (boundaryDACorner (k+1) ∘ₘ (μ : Measure Omega)) = boundaryDACorner k ∘ₘ (μ : Measure Omega)
    rw [Measure.comp_assoc, boundaryDACorner_consistent]⟩

theorem measurable_signedCoherentFamily : Measurable signedCoherentFamily := by
  apply Measurable.subtype_mk
  apply measurable_pi_iff.mpr
  intro k
  exact ((Measure.measurable_bind' (boundaryDACorner k).measurable).comp
    measurable_subtype_coe).subtype_mk

theorem injective_signedCoherentFamily : Function.Injective signedCoherentFamily := by
  intro μ ν h
  apply unitaryOrbitalBoundary.mixture.2.2.1
  apply coherent_law_ext (.finite thetaOne)
    (unitaryOrbitalBoundary.mix μ) (unitaryOrbitalBoundary.mix ν)
    ((unitaryOrbitalBoundary.mixture.2.1 μ).1) ((unitaryOrbitalBoundary.mixture.2.1 ν).1)
  intro k
  rw [signed_mix_row, signed_mix_row]
  exact congrArg (fun m : SignedCoherentFamily => (m.val k : Measure (Row (k+1)))) h

private theorem backward_signedCoherentFamily (m : SignedCoherentFamily) :
    BackwardMarginals (dixonAnderson (.finite thetaOne)) m.val := fun n => (m.property n).symm

private noncomputable def signedArrayExtension (m : SignedCoherentFamily) : ProbabilityMeasure Array :=
  orbitalBetaExtension (.finite thetaOne) m.val

private theorem measurable_signedArrayExtension : Measurable signedArrayExtension := by
  apply Measurable.subtype_mk
  let M (m : SignedCoherentFamily) := (signedArrayExtension m : Measure Array)
  have (m : SignedCoherentFamily) : IsFiniteMeasure (M m) := inferInstanceAs
    (IsFiniteMeasure (signedArrayExtension m : Measure Array))
  change Measurable M
  apply Measurable.measure_of_isPiSystem generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders
  · intro E hE
    obtain ⟨I, U, hU, rfl⟩ := (mem_measurableCylinders E).mp hE
    have hEq (m : SignedCoherentFamily) : M m (cylinder I U) =
        (iicPrefixMarginal (dixonAnderson (.finite thetaOne)) m.val (I.sup id))
          ((Finset.restrict₂ (π := fun n => Row (n+1)) I.subset_Iic_sup_id) ⁻¹' U) := by
      have hI := isProjectiveLimit_of_iic_marginals (dixonAnderson (.finite thetaOne))
        m.val (M m) (coherentExtensionMeasure_iic _ _ (backward_signedCoherentFamily m))
      change M m (I.restrict ⁻¹' U) = _
      rw [← Measure.map_apply (Finset.measurable_restrict (X := fun n => Row (n+1)) I) hU, hI I]
      rw [inducedFamily, Measure.map_apply
        (Finset.measurable_restrict₂ (X := fun n => Row (n+1)) I.subset_Iic_sup_id) hU]
    simp_rw [hEq]
    apply Measurable.comp (Measure.measurable_coe _)
    · unfold iicPrefixMarginal prefixMarginal finiteOrbitalMeasure
      have hrow : Measurable (fun m : SignedCoherentFamily =>
          (m.val (I.sup id) : Measure (Row (I.sup id + 1)))) :=
        measurable_subtype_coe.comp ((measurable_pi_apply (I.sup id)).comp measurable_subtype_coe)
      exact (Measure.measurable_map _ (prefixIicEquiv _).measurable).comp
        ((Measure.measurable_bind' (finiteOrbital _ _).measurable).comp hrow)
    · exact (Finset.measurable_restrict₂ (X := fun n => Row (n+1)) I.subset_Iic_sup_id) hU
  · simp only [measure_univ]
    exact measurable_const

private noncomputable def signedOrbitalRecovery : Array → Omega :=
  unitaryOrbitalBoundary.recovery.choose

private theorem measurable_signedOrbitalRecovery : Measurable signedOrbitalRecovery :=
  unitaryOrbitalBoundary.recovery.choose_spec.1

/-- Recover the signed boundary probability from its coherent finite rows. -/
noncomputable def recoverSignedBoundary (m : SignedCoherentFamily) : ProbabilityMeasure Omega :=
  (signedArrayExtension m).map signedOrbitalRecovery

theorem measurable_recoverSignedBoundary : Measurable recoverSignedBoundary := by
  apply Measurable.subtype_mk
  exact (Measure.measurable_map _ measurable_signedOrbitalRecovery).comp
    (measurable_subtype_coe.comp measurable_signedArrayExtension)

theorem signedCoherentFamily_recover (m : SignedCoherentFamily) :
    signedCoherentFamily (recoverSignedBoundary m) = m := by
  have hco := orbitalBetaExtension_coherent (.finite thetaOne) m.val
    (backward_signedCoherentFamily m)
  obtain ⟨ν,hν⟩ := unitaryOrbitalBoundary.mixture.2.2.2 (signedArrayExtension m) hco
  have hrec : recoverSignedBoundary m = ν := by
    apply ProbabilityMeasure.toMeasure_injective
    change (signedArrayExtension m : Measure Array).map signedOrbitalRecovery = (ν : Measure Omega)
    rw [← hν]
    exact (unitaryOrbitalBoundary.recovery.choose_spec.2.2 ν).2
  rw [hrec]
  apply Subtype.ext
  funext k
  apply ProbabilityMeasure.toMeasure_injective
  change boundaryDACorner k ∘ₘ (ν : Measure Omega) = (m.val k : Measure (Row (k+1)))
  rw [← signed_mix_row, hν]
  exact orbitalBetaExtension_row (.finite thetaOne) m.val (backward_signedCoherentFamily m) k

/-- The full signed probability boundary with the actual θ = 1 links. -/
noncomputable def signedOrbitalProbabilityBoundary :
    ProbabilityBoundary (E := fun n => Row (n + 1))
      (dixonAnderson (.finite thetaOne)) Omega where
  link := boundaryDACorner
  link_markov := boundaryDACorner_isMarkov
  link_consistent := boundaryDACorner_consistent
  identify :=
    { toFun := signedCoherentFamily
      invFun := recoverSignedBoundary
      left_inv := fun μ => injective_signedCoherentFamily
        (signedCoherentFamily_recover (signedCoherentFamily μ))
      right_inv := signedCoherentFamily_recover
      measurable_toFun := measurable_signedCoherentFamily
      measurable_invFun := measurable_recoverSignedBoundary }
  identify_apply := fun _ _ => rfl

/-- The signed law space carries the Borel sigma algebra of weak convergence. -/
theorem signedBoundary_borel_law :
    borel (ProbabilityMeasure Omega) =
      (inferInstance : MeasurableSpace (ProbabilityMeasure Omega)) :=
  borel_probabilityMeasure_eq_evaluation Omega

/-- Coherent signed families carry the Borel sigma algebra of their product
weak topology. -/
theorem signedCoherentFamily_borel :
    borel SignedCoherentFamily = (inferInstance : MeasurableSpace SignedCoherentFamily) := by
  let (n : ℕ) : SecondCountableTopology (ProbabilityMeasure (Row (n+1))) :=
    secondCountableTopology_probabilityMeasure (Row (n+1))
  let (n : ℕ) : BorelSpace (ProbabilityMeasure (Row (n+1))) :=
    ⟨(borel_probabilityMeasure_eq_evaluation (Row (n+1))).symm⟩
  exact (BorelSpace.measurable_eq (α := SignedCoherentFamily)).symm

set_option maxHeartbeats 400000 in
/-- Weak convergence of boundary laws gives weak convergence of every
finite signed marginal. -/
theorem continuous_signedCoherentFamily : Continuous signedCoherentFamily := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro k
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
  intro f
  have hgcont : Continuous (fun w : Omega => ∫ y, f y ∂boundaryDACorner k w) :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp
      (continuous_boundaryDACorner k)
  have hgbound (w : Omega) : ‖∫ y, f y ∂boundaryDACorner k w‖ ≤ ‖f‖ := by
    simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
      norm_integral_le_of_norm_le_const (μ := boundaryDACorner k w)
        (Filter.Eventually.of_forall fun y => f.norm_coe_le_norm y)
  let g : Omega →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun w => ∫ y, f y ∂boundaryDACorner k w) hgcont ‖f‖ hgbound
  have hEq (μ : ProbabilityMeasure Omega) :
      (∫ y, f y ∂((signedCoherentFamily μ).val k : Measure (Row (k+1)))) =
        ∫ w, g w ∂(μ : Measure Omega) := by
    let K : Kernel Unit Omega := Kernel.const Unit (μ : Measure Omega)
    have hInt : Integrable (f : Row (k+1) → ℝ) ((boundaryDACorner k ∘ₖ K) ()) :=
      f.integrable (μ := ((boundaryDACorner k ∘ₖ K) ()))
    change (∫ y, f y ∂boundaryDACorner k ∘ₘ (μ : Measure Omega)) =
      ∫ w, (∫ y, f y ∂boundaryDACorner k w) ∂(μ : Measure Omega)
    simpa only [Kernel.comp_apply, K, Kernel.const_apply] using
      (Kernel.integral_comp (η := boundaryDACorner k) (κ := K) (a := ()) hInt)
  exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).congr
    (fun μ => (hEq μ).symm)

/-- The actual measurable equivalence has the same forward weak continuity. -/
theorem continuous_signedOrbitalProbabilityBoundary_identify :
    Continuous signedOrbitalProbabilityBoundary.identify := continuous_signedCoherentFamily

/-- The signed boundary identification uses the literal pure corner kernels. -/
theorem signedOrbitalProbabilityBoundary_identify_apply
    (μ : ProbabilityMeasure Omega) (k : ℕ) :
    ((signedOrbitalProbabilityBoundary.identify μ).val k : Measure (Row (k+1))) =
      boundaryDACorner k ∘ₘ (μ : Measure Omega) := rfl

end ISDE
