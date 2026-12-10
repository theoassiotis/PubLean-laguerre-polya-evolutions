import ISDE.Intertwiners.Boundary
import ISDE.Intertwiners.LawBorel
import ISDE.Intertwiners.PositiveLinks

/-! The Borel probability-boundary identification for the positive
chambers, as required by Definition 2.3 and Proposition 2.19 of
arXiv:2408.00717v2. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

namespace ISDE

open OrbitalBeta OrbitalBeta.Draft OrbitalBeta.Foundations Approximation

private abbrev PositiveCoherentFamily :=
  CoherentFamily (E := fun n => WFin (n + 1)) positiveDALink

private theorem mix_row (ν : ProbabilityMeasure Omega) (k : ℕ) :
    (unitaryOrbitalBoundary.mix ν : Measure Array).map (fun a => a k) =
      boundaryDACorner k ∘ₘ (ν : Measure Omega) := by
  ext U hU
  rw [Measure.map_apply (measurable_pi_apply k) hU, Measure.bind_apply hU (Kernel.aemeasurable _),
    (unitaryOrbitalBoundary.mixture.2.1 ν).2 _ ((measurable_pi_apply k) hU)]
  apply lintegral_congr
  intro w
  rw [boundaryDACorner_apply, Measure.map_apply (measurable_pi_apply k) hU]

private theorem map_positiveBoundary_mix (μ : Measure OmegaPlus) (k : ℕ) :
    (positiveBoundaryLink k ∘ₘ μ).map orbitalRow =
      boundaryDACorner k ∘ₘ μ.map orbitalPositive := by
  rw [Measure.map_bind (Kernel.aemeasurable _) continuous_orbitalRow.measurable.aemeasurable,
    Measure.bind_map continuous_orbitalPositive.measurable.aemeasurable (Kernel.aemeasurable _)]
  simp_rw [map_positiveBoundaryLink]

private noncomputable def positiveCoherentFamily (μ : ProbabilityMeasure OmegaPlus) :
    PositiveCoherentFamily :=
  ⟨fun k => (positiveBoundaryLink k ∘ₘ (μ : Measure OmegaPlus)).toProbabilityMeasure, by
    intro k
    change positiveDALink k ∘ₘ (positiveBoundaryLink (k + 1) ∘ₘ (μ : Measure OmegaPlus)) =
      positiveBoundaryLink k ∘ₘ (μ : Measure OmegaPlus)
    rw [Measure.comp_assoc, positiveBoundaryLink_consistent]⟩

private theorem measurable_positiveCoherentFamily : Measurable positiveCoherentFamily := by
  apply Measurable.subtype_mk
  apply measurable_pi_iff.mpr
  intro k
  exact ((Measure.measurable_bind' (positiveBoundaryLink k).measurable).comp
    measurable_subtype_coe).subtype_mk

private theorem injective_positiveCoherentFamily : Function.Injective positiveCoherentFamily := by
  intro μ η h
  let μ' := μ.map orbitalPositive
  let η' := η.map orbitalPositive
  have he : unitaryOrbitalBoundary.mix μ' = unitaryOrbitalBoundary.mix η' := by
    apply coherent_law_ext (.finite thetaOne)
      (unitaryOrbitalBoundary.mix μ') (unitaryOrbitalBoundary.mix η')
      ((unitaryOrbitalBoundary.mixture.2.1 μ').1) ((unitaryOrbitalBoundary.mixture.2.1 η').1)
    intro k
    rw [mix_row, mix_row]
    have hk := congrArg (fun m : PositiveCoherentFamily =>
      (m.val k : Measure (WFin (k + 1)))) h
    change positiveBoundaryLink k ∘ₘ (μ : Measure OmegaPlus) =
      positiveBoundaryLink k ∘ₘ (η : Measure OmegaPlus) at hk
    simpa only [μ', η', ProbabilityMeasure.toMeasure_map, ← map_positiveBoundary_mix] using
      congrArg (Measure.map orbitalRow) hk
  have hμ := congrArg (fun m : ProbabilityMeasure Omega => (m : Measure Omega))
    (unitaryOrbitalBoundary.mixture.2.2.1 he)
  apply Subtype.ext
  exact isClosedEmbedding_orbitalPositive.measurableEmbedding.map_injective hμ

private noncomputable def fullRowFamily (m : PositiveCoherentFamily) : RowMarginals :=
  fun n => (m.val n).map orbitalRow

private theorem measurable_fullRowFamily : Measurable fullRowFamily := by
  apply measurable_pi_iff.mpr
  intro n
  exact ((Measure.measurable_map _ continuous_orbitalRow.measurable).comp
    (measurable_subtype_coe.comp ((measurable_pi_apply n).comp measurable_subtype_coe))).subtype_mk

private theorem backward_fullRowFamily (m : PositiveCoherentFamily) :
    BackwardMarginals (dixonAnderson (.finite thetaOne)) (fullRowFamily m) := by
  intro n
  change (m.val n : Measure (WFin (n + 1))).map orbitalRow =
    Measure.bind ((m.val (n + 1) : Measure (WFin (n + 2))).map orbitalRow)
      (dixonAnderson (.finite thetaOne) n)
  rw [← m.property n, Measure.bind_map continuous_orbitalRow.measurable.aemeasurable
    (Kernel.aemeasurable _)]
  change (Measure.bind (m.val (n + 1) : Measure (WFin (n+2))) (positiveDALink n)).map orbitalRow = _
  rw [Measure.map_bind (Kernel.aemeasurable _) continuous_orbitalRow.measurable.aemeasurable]
  simp_rw [map_positiveDALink]

private noncomputable def fullArrayExtension (m : PositiveCoherentFamily) : ProbabilityMeasure Array :=
  orbitalBetaExtension (.finite thetaOne) (fullRowFamily m)

private theorem measurable_fullArrayExtension : Measurable fullArrayExtension := by
  apply Measurable.subtype_mk
  let M (m : PositiveCoherentFamily) := (fullArrayExtension m : Measure Array)
  haveI (m : PositiveCoherentFamily) : IsFiniteMeasure (M m) := inferInstanceAs
    (IsFiniteMeasure (fullArrayExtension m : Measure Array))
  change Measurable M
  apply Measurable.measure_of_isPiSystem generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders
  · intro E hE
    obtain ⟨I, U, hU, rfl⟩ := (mem_measurableCylinders E).mp hE
    have hEq (m : PositiveCoherentFamily) : M m (cylinder I U) =
        (iicPrefixMarginal (dixonAnderson (.finite thetaOne)) (fullRowFamily m) (I.sup id))
          ((Finset.restrict₂ (π := fun n => Row (n+1)) I.subset_Iic_sup_id) ⁻¹' U) := by
      have hI := isProjectiveLimit_of_iic_marginals (dixonAnderson (.finite thetaOne))
        (fullRowFamily m) (M m) (coherentExtensionMeasure_iic _ _ (backward_fullRowFamily m))
      change M m (I.restrict ⁻¹' U) = _
      rw [← Measure.map_apply (Finset.measurable_restrict (X := fun n => Row (n+1)) I) hU, hI I]
      rw [inducedFamily, Measure.map_apply
        (Finset.measurable_restrict₂ (X := fun n => Row (n+1)) I.subset_Iic_sup_id) hU]
    simp_rw [hEq]
    apply Measurable.comp (Measure.measurable_coe _)
    · unfold iicPrefixMarginal prefixMarginal finiteOrbitalMeasure
      have hrow : Measurable (fun m : PositiveCoherentFamily =>
          (fullRowFamily m (I.sup id) : Measure (Row (I.sup id + 1)))) :=
        measurable_subtype_coe.comp ((measurable_pi_apply (I.sup id)).comp measurable_fullRowFamily)
      exact (Measure.measurable_map _ (prefixIicEquiv _).measurable).comp
        ((Measure.measurable_bind' (finiteOrbital _ _).measurable).comp hrow)
    · exact (Finset.measurable_restrict₂ (X := fun n => Row (n+1)) I.subset_Iic_sup_id) hU
  · simp only [measure_univ]
    exact measurable_const

private noncomputable def orbitalRecovery : Array → Omega :=
  unitaryOrbitalBoundary.recovery.choose

private theorem measurable_orbitalRecovery : Measurable orbitalRecovery :=
  unitaryOrbitalBoundary.recovery.choose_spec.1

private theorem fullArrayExtension_ae_nonnegative (m : PositiveCoherentFamily) :
    ∀ᵐ a ∂(fullArrayExtension m : Measure Array), ∀ n, a n ∈ nonnegativeOrbitalRows (n+1) := by
  apply ae_all_iff.mpr
  intro n
  have hrow := orbitalBetaExtension_row (.finite thetaOne) (fullRowFamily m)
    (backward_fullRowFamily m) n
  have hmap : ((fullArrayExtension m : Measure Array).map (fun a => a n)) =
      (m.val n : Measure (WFin (n+1))).map orbitalRow := hrow
  apply ae_iff.mpr
  let S := (nonnegativeOrbitalRows (n+1))ᶜ
  have hS : MeasurableSet S := (isClosed_nonnegativeOrbitalRows _).isOpen_compl.measurableSet
  change (fullArrayExtension m : Measure Array) ((fun a : Array => a n) ⁻¹' S) = 0
  rw [← Measure.map_apply (measurable_pi_apply n) hS,
    hmap, Measure.map_apply continuous_orbitalRow.measurable
      (isClosed_nonnegativeOrbitalRows _).isOpen_compl.measurableSet]
  rw [show orbitalRow ⁻¹' (nonnegativeOrbitalRows (n+1))ᶜ = ∅ from
    Set.eq_empty_iff_forall_notMem.mpr fun b hb => hb b.property.2, measure_empty]

private theorem recoveredOrbitalLaw_ae_positive (m : PositiveCoherentFamily) :
    ∀ᵐ w ∂(fullArrayExtension m : Measure Array).map orbitalRecovery, w ∈ range orbitalPositive := by
  have hco := orbitalBetaExtension_coherent (.finite thetaOne) (fullRowFamily m)
    (backward_fullRowFamily m)
  obtain ⟨ν, hν⟩ := unitaryOrbitalBoundary.mixture.2.2.2 (fullArrayExtension m) hco
  have hov : ∀ᵐ a ∂(fullArrayExtension m : Measure Array), OVLimit a (orbitalRecovery a) := by
    rw [← hν]
    exact (unitaryOrbitalBoundary.recovery.choose_spec.2.2 ν).1
  apply (ae_map_iff measurable_orbitalRecovery.aemeasurable
    isClosedEmbedding_orbitalPositive.isClosed_range.measurableSet).mpr
  filter_upwards [fullArrayExtension_ae_nonnegative m, hov] with a ha hlim
  exact mem_range_orbitalPositive_of_nonnegative_ovLimit ha hlim

private noncomputable def recoverPositiveBoundary (m : PositiveCoherentFamily) :
    ProbabilityMeasure OmegaPlus :=
  let ν := (fullArrayExtension m : Measure Array).map orbitalRecovery
  ⟨ν.comap orbitalPositive,
    isClosedEmbedding_orbitalPositive.measurableEmbedding.isProbabilityMeasure_comap
      (recoveredOrbitalLaw_ae_positive m)⟩

private theorem measurable_recoverPositiveBoundary : Measurable recoverPositiveBoundary := by
  apply Measurable.subtype_mk
  apply Measure.measurable_of_measurable_coe
  intro A hA
  change Measurable (fun m : PositiveCoherentFamily => (recoverPositiveBoundary m : Measure OmegaPlus) A)
  have he (m : PositiveCoherentFamily) :
      (recoverPositiveBoundary m : Measure OmegaPlus) A =
        ((fullArrayExtension m : Measure Array).map orbitalRecovery) (orbitalPositive '' A) := by
    exact isClosedEmbedding_orbitalPositive.measurableEmbedding.comap_apply _ A
  simp_rw [he]
  exact (Measure.measurable_coe
    (isClosedEmbedding_orbitalPositive.measurableEmbedding.measurableSet_image.mpr hA)).comp
    ((Measure.measurable_map _ measurable_orbitalRecovery).comp
      (measurable_subtype_coe.comp measurable_fullArrayExtension))

private theorem positiveCoherentFamily_recover (m : PositiveCoherentFamily) :
    positiveCoherentFamily (recoverPositiveBoundary m) = m := by
  let μ := recoverPositiveBoundary m
  have hco := orbitalBetaExtension_coherent (.finite thetaOne) (fullRowFamily m)
    (backward_fullRowFamily m)
  obtain ⟨ν, hν⟩ := unitaryOrbitalBoundary.mixture.2.2.2 (fullArrayExtension m) hco
  have hmap : (μ : Measure OmegaPlus).map orbitalPositive = (ν : Measure Omega) := by
    change Measure.map orbitalPositive
      (((fullArrayExtension m : Measure Array).map orbitalRecovery).comap orbitalPositive) = (ν : Measure Omega)
    rw [isClosedEmbedding_orbitalPositive.measurableEmbedding.map_comap,
      Measure.restrict_eq_self_of_ae_mem (recoveredOrbitalLaw_ae_positive m), ← hν]
    exact (unitaryOrbitalBoundary.recovery.choose_spec.2.2 ν).2
  apply Subtype.ext
  funext k
  apply Subtype.ext
  change positiveBoundaryLink k ∘ₘ (μ : Measure OmegaPlus) = (m.val k : Measure (WFin (k+1)))
  apply (measurableEmbedding_orbitalRow (k+1)).map_injective
  rw [map_positiveBoundary_mix, hmap, ← mix_row, hν]
  exact orbitalBetaExtension_row (.finite thetaOne) (fullRowFamily m) (backward_fullRowFamily m) k

/-- The concrete Borel identification for the positive orbital links. -/
noncomputable def positiveOrbitalProbabilityBoundary :
    ProbabilityBoundary (E := fun n => WFin (n + 1)) positiveDALink OmegaPlus where
  link := positiveBoundaryLink
  link_markov := positiveBoundaryLink_isMarkov
  link_consistent := positiveBoundaryLink_consistent
  identify :=
    { toFun := positiveCoherentFamily
      invFun := recoverPositiveBoundary
      left_inv := fun μ => injective_positiveCoherentFamily
        (positiveCoherentFamily_recover (positiveCoherentFamily μ))
      right_inv := positiveCoherentFamily_recover
      measurable_toFun := measurable_positiveCoherentFamily
      measurable_invFun := measurable_recoverPositiveBoundary }
  identify_apply := fun _ _ => rfl

/-- The evaluation sigma algebra on the domain of the identification is
the Borel sigma algebra of its weak probability topology. -/
theorem positiveBoundary_borel_law :
    borel (ProbabilityMeasure OmegaPlus) =
      (inferInstance : MeasurableSpace (ProbabilityMeasure OmegaPlus)) :=
  borel_probabilityMeasure_eq_evaluation OmegaPlus

/-- The sigma algebra on the coherent families is the Borel sigma algebra of
the subspace of the product of the finite weak probability topologies. -/
theorem positiveCoherentFamily_borel :
    borel (CoherentFamily (E := fun n => WFin (n + 1)) positiveDALink) =
      (inferInstance : MeasurableSpace (CoherentFamily (E := fun n => WFin (n + 1)) positiveDALink)) := by
  letI (n : ℕ) : SecondCountableTopology (ProbabilityMeasure (WFin (n + 1))) :=
    secondCountableTopology_probabilityMeasure (WFin (n + 1))
  letI (n : ℕ) : BorelSpace (ProbabilityMeasure (WFin (n + 1))) :=
    ⟨(borel_probabilityMeasure_eq_evaluation (WFin (n + 1))).symm⟩
  exact (BorelSpace.measurable_eq (α := PositiveCoherentFamily)).symm

end ISDE
