import ISDE.WeakSolution
import Mathlib.Probability.Process.Adapted

/-! Law transport for a countable Brownian family and an adapted state.
All Brownian paths remain independent, and the full increment vector
remains independent of the natural joint history. -/

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped NNReal ProbabilityTheory

namespace ISDE

abbrev JointDrivenPath (E I : Type*) [TopologicalSpace E] := Path E × (I → Path ℝ)

def jointDrivenEvaluation {E I : Type*} [TopologicalSpace E]
    (t : Time) (p : JointDrivenPath E I) : E × (I → ℝ) :=
  (p.1 t, fun i => p.2 i t)

theorem measurable_jointDrivenEvaluation {E I : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] (t : Time) :
    Measurable (jointDrivenEvaluation (E := E) (I := I) t) :=
  ((ContinuousMap.measurable_eval t).comp measurable_fst).prodMk
    (Measurable.of_eval fun i => (ContinuousMap.measurable_eval t).comp
      ((measurable_pi_apply i).comp measurable_snd))

private theorem iIndepFun_map_of_pullback {Ω S I E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace E]
    {μ : Measure Ω} {G : Ω → S} (hG : Measurable G)
    {B : I → S → E} (hB : ∀ i, Measurable (B i))
    (h : iIndepFun (fun i => B i ∘ G) μ) : iIndepFun B (μ.map G) := by
  apply (iIndepFun_iff _ _ _).mpr
  intro J A hA
  have hAm (i : I) (hi : i ∈ J) : MeasurableSet (A i) := (hB i).comap_le _ (hA i hi)
  have hPre (i : I) (hi : i ∈ J) : MeasurableSet[(inferInstance : MeasurableSpace E).comap (B i ∘ G)]
      (G ⁻¹' A i) := by
    rw [← MeasurableSpace.comap_comp]
    exact (comap_measurable G) (hA i hi)
  have hm : MeasurableSet (⋂ i ∈ J, A i) :=
    MeasurableSet.biInter J.countable_toSet hAm
  rw [Measure.map_apply hG hm]
  have he : G ⁻¹' (⋂ i ∈ J, A i) = ⋂ i ∈ J, G ⁻¹' A i := by ext w; simp
  rw [he, h.meas_biInter hPre]
  exact Finset.prod_congr rfl fun i hi => (Measure.map_apply hG (hAm i hi)).symm

private theorem indepFun_map_of_pullback {Ω S A B : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace B]
    {P : Measure Ω} [IsFiniteMeasure P] {G : Ω → S} (hG : Measurable G)
    {f : S → A} {g : S → B} (hf : Measurable f) (hg : Measurable g)
    (h : IndepFun (f ∘ G) (g ∘ G) P) : IndepFun f g (P.map G) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable,
    Measure.map_map (hf.prodMk hg) hG, Measure.map_map hf hG, Measure.map_map hg hG]
  exact h.map_prod_eq_prod_map_map (hf.comp hG).aemeasurable (hg.comp hG).aemeasurable

/-- Push a state and its Brownian drivers together to their canonical
joint path space, where the full joint past is used. -/
theorem brownianDrivers_jointPathMap {Ω E I : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [MetrizableSpace E]
    [SecondCountableTopology E] [Countable I]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration Time (inferInstance : MeasurableSpace Ω))
    (X : Ω → Path E) (hX : Measurable X) (hXa : ∀ t, Measurable[ℱ t, inferInstance] (fun w => X w t))
    (B : I → Ω → Path ℝ) (hB : BrownianDrivers P ℱ B) :
    let G (w : Ω) : JointDrivenPath E I := (X w, fun i => B i w)
    BrownianDrivers (P.map G) (Filtration.natural jointDrivenEvaluation
      (fun t => (measurable_jointDrivenEvaluation t).stronglyMeasurable))
      (fun i (p : JointDrivenPath E I) => p.2 i) := by
  obtain ⟨hBa,hBm,hB0,hBi,hInc⟩ := hB
  let G (w : Ω) : JointDrivenPath E I := (X w, fun i => B i w)
  let Y := jointDrivenEvaluation (E := E) (I := I)
  let hY (t : Time) := (measurable_jointDrivenEvaluation (E := E) (I := I) t).stronglyMeasurable
  have hG : Measurable G := hX.prodMk (Measurable.of_eval hBm)
  have hmB (i : I) : Measurable (fun p : JointDrivenPath E I => p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  refine ⟨?_,hmB,?_,iIndepFun_map_of_pullback hG hmB hBi,?_⟩
  · intro i t
    exact ((measurable_pi_apply i).comp measurable_snd).comp
      ((Filtration.stronglyAdapted_natural (u := Y) hY) t).measurable
  · have hSet : MeasurableSet {p : JointDrivenPath E I | ∀ i, p.2 i 0 = 0} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => measurableSet_eq_fun
        ((ContinuousMap.measurable_eval 0).comp (hmB i)) measurable_const
    exact (ae_map_iff hG.aemeasurable hSet).mpr hB0
  · intro s t hst
    let Δ (p : JointDrivenPath E I) (i : I) := p.2 i t - p.2 i s
    have hΔ : Measurable Δ := Measurable.of_eval fun i =>
      ((ContinuousMap.measurable_eval t).comp (hmB i)).sub
        ((ContinuousMap.measurable_eval s).comp (hmB i))
    refine ⟨fun i => ?_,?_⟩
    · change (P.map G).map (fun p => Δ p i) = _
      have he : Measurable (fun p => Δ p i) := (measurable_pi_apply i).comp hΔ
      rw [Measure.map_map he hG]
      exact (hInc s t hst).1 i
    · let H (p : JointDrivenPath E I) (u : Iic s) := Y u p
      have hHa : Measurable[ℱ s, inferInstance] (H ∘ G) := by
        apply (@measurable_pi_iff Ω (Iic s) (fun _ => E × (I → ℝ)) (ℱ s) _ _).mpr
        intro u
        have hState := (hXa u).mono (ℱ.mono u.property) le_rfl
        have hBrown : Measurable[ℱ s, inferInstance] (fun w i => B i w u) :=
          (@measurable_pi_iff Ω I (fun _ => ℝ) (ℱ s) _ _).mpr
            fun i => (hBa i u).mono (ℱ.mono u.property) le_rfl
        exact hState.prodMk hBrown
      have hHm : Measurable H := Measurable.of_eval fun u => measurable_jointDrivenEvaluation u
      have hSource := (IndepFun_iff (Δ ∘ G) (H ∘ G) P).mpr (fun A C hA hC =>
        (Indep_iff _ _ _).mp ((hInc s t hst).2) _ _ hA (hHa.comap_le _ hC))
      have hInd := indepFun_map_of_pullback hG hΔ hHm hSource
      rw [Filtration.natural_eq_comap]
      exact (IndepFun_iff_Indep Δ H (P.map G)).mp hInd

end ISDE
