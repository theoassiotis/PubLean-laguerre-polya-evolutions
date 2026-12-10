import ISDE.Characteristic.ExactPositiveTimeMass
import ISDE.Characteristic.ProjectedMarkov
import ISDE.Characteristic.ProjectedPathSupport
import ISDE.Characteristic.ProjectedResidualPrimitive
import ISDE.Characteristic.ResidualLocalizationAugmented
import ISDE.Probability.JointPathBrownian
import ISDE.Statements




open Filter Function MeasureTheory Set
open scoped Interval NNReal Topology

namespace ISDE



def HasResidualBrownianRepresentation (η : ℝ) (μ : ProbabilityMeasure (Path OmegaPlus)) : Prop :=
  ∃ B : ℕ → Path OmegaPlus → Path ℝ,
    BrownianDrivers μ.toMeasure (augmentedPathFiltration μ.toMeasure) B ∧
    ∀ i t, TendstoInMeasure μ.toMeasure
      (fun n p => itoSum (fun s => (particles (p s)).val i) (B i p) t n) atTop
      (enhancedParticleResidual η i t)

private theorem measurable_jointDrivenParticleItoSum (i : ℕ) (t : Time) (n : ℕ) :
    Measurable (fun z : JointDrivenPath WPlus ℕ =>
      itoSum (fun s => (z.1 s).val i) (z.2 i) t n) := by
  unfold itoSum
  apply Finset.measurable_sum
  intro k _
  have h₁ (u : Time) : Measurable (fun p : JointDrivenPath WPlus ℕ => (p.1 u).val i) :=
    ((measurable_pi_apply i).comp measurable_subtype_coe).comp
      ((ContinuousMap.measurable_eval u).comp measurable_fst)
  have h₂ (u : Time) : Measurable (fun p : JointDrivenPath WPlus ℕ => p.2 i u) :=
    (ContinuousMap.measurable_eval u).comp ((measurable_pi_apply i).comp measurable_snd)
  exact (h₁ _).mul ((h₂ _).sub (h₂ _))



theorem isISDELaw_projected_of_residualBrownianRepresentation
    {η : ℝ} (μ : ProbabilityMeasure (Path OmegaPlus))
    (hStrict : ∀ᵐ p ∂μ.toMeasure, ∀ t, IsStrict (particles (p t)))
    (hMass : ∀ᵐ p ∂μ.toMeasure, ∀ t, massTimeIntegral (fun s => excessParticleMass (p s)) t = 0)
    (hRep : HasResidualBrownianRepresentation η μ) :
    IsISDELaw η (projectedLaw μ) := by
  refine ⟨ae_strict_summable_projectedLaw hStrict,?_⟩
  obtain ⟨B,hB,hIto⟩ := hRep
  let G (p : Path OmegaPlus) : JointDrivenPath WPlus ℕ := (projectPath p, fun i => B i p)
  let ν := μ.map G
  let μp := (projectedLaw μ).toMeasure
  have hG : Measurable G := measurable_projectPath.prodMk (Measurable.of_eval hB.2.1)
  have hν : ν.toMeasure = μ.toMeasure.map G := by
    change (μ.map G).toMeasure = _
    rw [ProbabilityMeasure.toMeasure_map]
  have hμp : μp = μ.toMeasure.map projectPath := by
    change (μ.map projectPath).toMeasure = _
    rw [ProbabilityMeasure.toMeasure_map]
  have hProj : ν.map Prod.fst = projectedLaw μ := by
    apply ProbabilityMeasure.toMeasure_injective
    change (ν.map Prod.fst).toMeasure = μp
    rw [ProbabilityMeasure.toMeasure_map, hν, hμp, Measure.map_map measurable_fst hG]
    rfl
  have hX : ∀ t, Measurable[augmentedPathFiltration μ.toMeasure t, inferInstance]
      (fun p : Path OmegaPlus => projectPath p t) := by
    intro t
    apply (MatrixBougerol.RelativeNullAugmentation.stronglyAdapted_mono μ.toMeasure pathFiltration _ ?_ t).measurable
    intro s
    have he : StronglyAdapted pathFiltration (fun u (p : Path OmegaPlus) => p u) :=
      Filtration.stronglyAdapted_natural (fun u => (ContinuousMap.measurable_eval u).stronglyMeasurable)
    exact continuous_particles.comp_stronglyMeasurable (he s)
  have hDrivers := brownianDrivers_jointPathMap μ.toMeasure (augmentedPathFiltration μ.toMeasure)
    projectPath measurable_projectPath hX B hB
  have hD (i : ℕ) : ∀ᵐ p ∂μp, ∀ a b, IntervalIntegrable (projectedDriftRate η i p) volume a b := by
    rw [hμp]
    exact ae_projectedDriftRate_intervalIntegrable_map projectPath measurable_projectPath η i
      (hStrict.mono fun p hp a b => intervalIntegrable_infiniteDrift_of_strict_path η i p hp a b)
  have hVersions (i : ℕ) := Finite.exists_continuousPath_version (P := μp) 0
    (projectedParticleResidual η i) (measurable_projectedParticleResidual η i)
      ((hD i).mono fun p hp => continuous_projectedParticleResidual η i p hp)
  choose J hJ hJe using hVersions
  have hPulled (i : ℕ) : ∀ᵐ p ∂μ.toMeasure, ∀ t,
      J i (projectPath p) t = projectedParticleResidual η i t (projectPath p) :=
    ae_of_ae_map measurable_projectPath.aemeasurable (hμp ▸ hJe i)
  have hRes (i : ℕ) : ∀ᵐ p ∂μ.toMeasure, ∀ t,
      J i (projectPath p) t = enhancedParticleResidual η i t p := by
    filter_upwards [hPulled i,hStrict,hMass] with p he hp h₀ t
    exact (he t).trans (projectedParticleResidual_projectPath_eq η i p hp t (h₀ t))
  have hFst : ν.toMeasure.map Prod.fst = μp := by
    rw [← ProbabilityMeasure.toMeasure_map, hProj]
  have hAll : ∀ᵐ p ∂μp, ∀ i,
      (∀ a b, IntervalIntegrable (projectedDriftRate η i p) volume a b) ∧
      (∀ t, J i p t = projectedParticleResidual η i t p) :=
    ae_all_iff.mpr (fun i => (hD i).and (hJe i))
  refine ⟨ν,hProj,?_⟩
  refine ⟨(fun t => (measurable_jointDrivenEvaluation t).stronglyMeasurable),?_,
    (fun i z => J i z.1), (fun i => (hJ i).comp measurable_fst),?_,?_⟩
  · rw [hν]
    exact hDrivers
  · intro i t
    rw [hν]
    apply (Finite.tendstoInMeasure_map_iff_pullback hG (measurable_jointDrivenParticleItoSum i t)
      ((ContinuousMap.measurable_eval t).comp ((hJ i).comp measurable_fst))).mpr
    exact TendstoInMeasure.congr (fun _ => EventuallyEq.rfl)
      ((hRes i).mono fun _ he => (he t).symm) (hIto i t)
  · have hP := ae_of_ae_map measurable_fst.aemeasurable (hFst.symm ▸ hAll)
    filter_upwards [hP] with z hz i t
    have h := hz i
    refine ⟨h.1 _ _,?_⟩
    rw [h.2 t]
    unfold projectedParticleResidual projectedDriftRate
    ring

/-- All conclusions of Theorem 1.4 follow from the checked drift,
localization and projection results once Brownian reconstruction is supplied. -/
theorem theorem1_4_of_residualBrownianRepresentation
    (hRep : ∀ (η : ℝ) (F : FiniteSystem η) (P : MarkovSemigroup OmegaPlus) (Q : PathFamily P),
      IsScalingLimit F Q → ∀ a, IsStrict (particles a) →
        HasResidualBrownianRepresentation η (pointLaw Q a)) : Theorem1_4 := by
  intro η F P Q _ hScale a ha
  have hs := ae_strict_pointLaw_of_isScalingLimit F Q hScale a ha
  have hm := (ae_exactMass_positive_of_isScalingLimit F Q hScale a ha).mono fun _ hp => hp.1
  exact ⟨isISDELaw_projected_of_residualBrownianRepresentation (pointLaw Q a) hs hm
    (hRep η F P Q hScale a ha), fun b hb hγ => theorem4_9 F Q hScale a b ha hb hγ,
    projectedMass_continuous_iff_initialExact F Q hScale a ha, projectedMarkov_of_initialExact F Q hScale a ha⟩

end ISDE
