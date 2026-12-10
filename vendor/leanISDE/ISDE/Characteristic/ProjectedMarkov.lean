import ISDE.Characteristic.ProjectedMassLaws
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! Proposition 4.10. The exact mass graph allows the kernel
conditional expectation to be expressed using the current particle row. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory Topology

namespace ISDE

private theorem stopPathAtTime_projectPath (p : Path OmegaPlus) (s : Time) :
    stopPathAtTime (projectPath p) s = projectPath (stopPathAtTime p s) :=
  ContinuousMap.ext fun _ => rfl

private theorem measurable_projectPath_pathFiltration (s : Time) :
    Measurable[pathFiltration (E := OmegaPlus) s, pathFiltration (E := WPlus) s] projectPath := by
  intro A hA
  rw [pathFiltration_eq_comap_stopPathAtTime] at hA
  obtain ⟨B,hB,rfl⟩ := hA
  have he := measurable_projectPath.comp (measurable_stopPathAtTime_pathFiltration (E := OmegaPlus) s)
  have h := he hB
  convert h using 1
  ext p
  simp only [mem_preimage, comp_apply, stopPathAtTime_projectPath]

private theorem pointLaw_setIntegral_future_eq {P : MarkovSemigroup OmegaPlus}
    (Q : PathFamily P) (a : OmegaPlus) (s t : Time) (hst : s ≤ t)
    (A : Set (Path OmegaPlus)) (hA : MeasurableSet[pathFiltration s] A)
    (f : OmegaPlus → ℝ) (hf : Measurable f) (hB : ∀ z, |f z| ≤ 1) :
    (∫ p in A, f (p t) ∂(pointLaw Q a).toMeasure) =
      ∫ p in A, (∫ y, f y ∂P.kernel (t-s) (p s)) ∂(pointLaw Q a).toMeasure := by
  have hd : pathLaw Q (diracProba a) = pointLaw Q a := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.dirac_bind Q.kernel.measurable a
  let τ : Path OmegaPlus → WithTop Time := fun _ => s
  have hτ : IsStoppingTime pathFiltration τ := isStoppingTime_const _ s
  have hfin : ∀ᵐ p ∂(pathLaw Q (diracProba a)).toMeasure, τ p ≠ ⊤ :=
    Eventually.of_forall fun _ => WithTop.coe_ne_top
  have hA' : MeasurableSet[hτ.measurableSpace] A := by
    change MeasurableSet[(isStoppingTime_const pathFiltration s).measurableSpace] A
    rwa [IsStoppingTime.measurableSpace_const]
  rw [← hd]
  have h := Q.strongMarkov (diracProba a) τ hτ hfin (t-s) A hA' f hf hB
  simpa only [τ, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe,
    add_tsub_cancel_of_le hst, pathLaw] using h

theorem projectedMarkov_of_ae_massExact {P : MarkovSemigroup OmegaPlus} (Q : PathFamily P)
    (a : OmegaPlus) (hMass : ∀ᵐ p ∂(pointLaw Q a).toMeasure, ∀ s, MassIsExact (p s)) :
    HasProjectedMarkovProperty (projectedLaw (pointLaw Q a)) := by
  intro s t hst B hB
  let μ := (pointLaw Q a).toMeasure
  let ν := (projectedLaw (pointLaw Q a)).toMeasure
  let f : WPlus → ℝ := B.indicator (fun _ => 1)
  let X (p : Path WPlus) := p s
  let Y (p : Path WPlus) := f (p t)
  let F : OmegaPlus → ℝ := f ∘ particles
  let G (z : OmegaPlus) := ∫ y, F y ∂P.kernel (t-s) z
  have hf : Measurable f := measurable_const.indicator hB
  have hfNorm (x : WPlus) : ‖f x‖ ≤ 1 := by
    by_cases hx : x ∈ B <;> simp [f,hx]
  have hF : Measurable F := hf.comp continuous_particles.measurable
  have hFNorm (x : OmegaPlus) : |F x| ≤ 1 := by
    change |f (particles x)| ≤ 1
    rw [← Real.norm_eq_abs]
    exact hfNorm (particles x)
  have hG : Measurable G :=
    (hF.stronglyMeasurable.integral_kernel (κ := P.kernel (t-s))).measurable
  have hGNorm (x : OmegaPlus) : ‖G x‖ ≤ 1 := by
    let _ := P.markov (t-s)
    have h := norm_integral_le_of_norm_le_const (μ := P.kernel (t-s) x)
      (Eventually.of_forall (fun y => hfNorm (particles y)))
    simpa only [G, F, comp_apply, one_mul, measureReal_def, measure_univ, ENNReal.toReal_one] using h
  let π := {a : OmegaPlus | MassIsExact a}.domRestrict particles
  let g : WPlus → ℝ := Function.extend π (G ∘ Subtype.val) (fun _ => 0)
  have hπ : MeasurableEmbedding π := measurableEmbedding_particles_exactMass
  have hg : Measurable g := hπ.measurable_extend (hG.comp measurable_subtype_coe) measurable_const
  have hg_eq (z : OmegaPlus) (hz : MassIsExact z) : g (particles z) = G z :=
    hπ.injective.extend_apply (G ∘ Subtype.val) (fun _ => 0) ⟨z,hz⟩
  have hgNorm (x : WPlus) : ‖g x‖ ≤ 1 := by
    by_cases hx : x ∈ range π
    · obtain ⟨z,rfl⟩ := hx
      rw [show g (π z) = G z.val from hπ.injective.extend_apply _ _ z]
      exact hGNorm z.val
    · have hx' : ¬∃ z, π z = x := hx
      simp [g, Function.extend_apply' _ _ _ hx']
  let V : Path WPlus → ℝ := g ∘ X
  have hXm : Measurable[ContinuousMap.measurableSpace, inferInstance] X := ContinuousMap.measurable_eval s
  have hYm : Measurable[ContinuousMap.measurableSpace, inferInstance] Y := hf.comp (ContinuousMap.measurable_eval t)
  have hVm : Measurable[ContinuousMap.measurableSpace, inferInstance] V := hg.comp hXm
  have hYi : Integrable Y ν := (integrable_const (1:ℝ)).mono'
    hYm.stronglyMeasurable.aestronglyMeasurable (Eventually.of_forall fun p => hfNorm (p t))
  have hVi : Integrable V ν := (integrable_const (1:ℝ)).mono'
    hVm.stronglyMeasurable.aestronglyMeasurable (Eventually.of_forall fun p => hgNorm (p s))
  have hMap : ν = μ.map projectPath := by
    change ((pointLaw Q a).map projectPath).toMeasure = μ.map projectPath
    rw [ProbabilityMeasure.toMeasure_map]
  have hSets (A : Set (Path WPlus)) (hA : MeasurableSet[pathFiltration s] A) :
      (∫ p in A, V p ∂ν) = ∫ p in A, Y p ∂ν := by
    have hAm := pathFiltration.le s A hA
    have hpast := measurable_projectPath_pathFiltration s hA
    have h := pointLaw_setIntegral_future_eq Q a s t hst (projectPath ⁻¹' A) hpast F hF hFNorm
    rw [hMap, setIntegral_map hAm hVm.stronglyMeasurable.aestronglyMeasurable
      measurable_projectPath.aemeasurable, setIntegral_map hAm hYm.stronglyMeasurable.aestronglyMeasurable
      measurable_projectPath.aemeasurable]
    apply Eq.trans _ h.symm
    apply integral_congr_ae
    apply ae_restrict_of_ae
    exact hMass.mono fun p hp => hg_eq (p s) (hp s)
  have hXs : Measurable[pathFiltration s, inferInstance] X :=
    (Filtration.stronglyAdapted_natural
      (fun r => (ContinuousMap.measurable_eval r).stronglyMeasurable) s).measurable
  have hm : MeasurableSpace.comap X inferInstance ≤ pathFiltration s := hXs.comap_le
  have hg_s : StronglyMeasurable[MeasurableSpace.comap X inferInstance] V :=
    (hg.comp (comap_measurable X)).stronglyMeasurable
  have hS := ae_eq_condExp_of_forall_setIntegral_eq (pathFiltration.le s) hYi
    (fun _ _ _ => hVi.integrableOn) (fun A hA _ => hSets A hA)
    ((hg_s.mono hm).aestronglyMeasurable)
  have hcur := ae_eq_condExp_of_forall_setIntegral_eq (hm.trans (pathFiltration.le s)) hYi
    (fun _ _ _ => hVi.integrableOn) (fun A hA _ => hSets A (hm _ hA)) hg_s.aestronglyMeasurable
  exact hS.symm.trans hcur

/-- At the distinguished initial enhancement, conditioning on the past
of the particles reduces to conditioning on just the current row. -/
theorem projectedMarkov_of_initialExact {η : ℝ} (F : FiniteSystem η)
    {P : MarkovSemigroup OmegaPlus} (Q : PathFamily P) (hScale : IsScalingLimit F Q)
    (a : OmegaPlus) (ha : IsStrict (particles a)) (hExact : MassIsExact a) :
    HasProjectedMarkovProperty (projectedLaw (pointLaw Q a)) := by
  apply projectedMarkov_of_ae_massExact Q a
  filter_upwards [ae_pointLaw_initial Q a, ae_exactMass_positive_of_isScalingLimit F Q hScale a ha] with p h₀ hp s
  rcases eq_zero_or_pos s with rfl | hs
  · rwa [h₀]
  · exact hp.2 s hs

end ISDE
