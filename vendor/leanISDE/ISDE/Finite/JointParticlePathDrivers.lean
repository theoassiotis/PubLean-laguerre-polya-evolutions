import ISDE.Finite.MatrixRestartBasis
import ISDE.WeakSolution

/-! Push forward the state and the driving Brownian paths together.
The Brownian increments remain independent of the complete joint past in
the canonical natural filtration. -/

open Filter Function MeasureTheory ProbabilityTheory Set Topology TopologicalSpace
open scoped NNReal ProbabilityTheory Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A measurable process with almost surely continuous paths has a
measurable continuous-path version agreeing simultaneously at all times. -/
theorem exists_continuousPath_version {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [MetrizableSpace E]
    (e₀ : E) (X : Time → Ω → E) (hXm : ∀ t, Measurable (X t))
    (hX : ∀ᵐ w ∂P, Continuous (fun t => X t w)) :
    ∃ V : Ω → Path E, Measurable V ∧ ∀ᵐ w ∂P, ∀ t, V w t = X t w := by
  classical
  let C : Set Ω := {w | Continuous (fun t => X t w)}
  obtain ⟨B,hCB,hBm,hB₀⟩ := exists_measurable_superset_of_null (ae_iff.mp hX : P Cᶜ = 0)
  have hGood (w : Ω) (hw : w ∉ B) : w ∈ C := by
    by_contra hn
    exact hw (hCB hn)
  let V (w : Ω) : Path E := if hw : w ∉ B then ⟨fun t => X t w, hGood w hw⟩ else ContinuousMap.const _ e₀
  have hV (w : Ω) (t : Time) : V w t = if w ∉ B then X t w else e₀ := by
    by_cases hw : w ∈ B <;> simp [V,hw]
  refine ⟨V,ContinuousMap.measurable_iff_eval.mpr (fun t => ?_),?_⟩
  · simpa only [hV] using (hXm t).ite hBm.compl measurable_const
  · have hAe : ∀ᵐ w ∂P, w ∉ B := by
      have hB' : {w | ¬w ∉ B} = B := by ext w; simp
      rw [ae_iff,hB']
      exact hB₀
    exact hAe.mono fun w hw t => by simp only [hV, ite_eq_left hw]

variable {N : ℕ}

abbrev JointParticlePath (N : ℕ) := Path (WFin N) × (Fin N → Path ℝ)

def jointParticleEvaluation (t : Time) (p : JointParticlePath N) : WFin N × (Fin N → ℝ) :=
  (p.1 t, fun i => p.2 i t)

theorem measurable_jointParticleEvaluation (t : Time) :
    Measurable (jointParticleEvaluation (N := N) t) :=
  ((ContinuousMap.measurable_eval t).comp measurable_fst).prodMk
    (Measurable.of_eval fun i => (ContinuousMap.measurable_eval t).comp ((measurable_pi_apply i).comp measurable_snd))

private theorem measurableEmbedding_ambientParticleObservation :
    MeasurableEmbedding (fun u : WFin N × (Fin N → ℝ) => (u.1.val, u.2)) := by
  have h : IsClosed {x : Fin N → ℝ | Antitone x ∧ ∀ i, 0 ≤ x i} := by
    have he : {x : Fin N → ℝ | Antitone x ∧ ∀ i, 0 ≤ x i} =
        {x | Antitone x} ∩ ⋂ i : Fin N, {x | 0 ≤ x i} := by ext x; simp
    rw [he]
    exact isClosed_antitone.inter (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i))
  exact (MeasurableEmbedding.subtype_coe h.measurableSet).prodMap MeasurableEmbedding.id

private theorem indepFun_map_iff {S A B : Type*} [MeasurableSpace S]
    [MeasurableSpace A] [MeasurableSpace B] {G : Ω → S} (hG : Measurable G) [IsFiniteMeasure P]
    {f : S → A} {g : S → B} (hf : Measurable f) (hg : Measurable g) :
    IndepFun f g (P.map G) ↔ IndepFun (f ∘ G) (g ∘ G) P := by
  rw [indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable,
    indepFun_iff_map_prod_eq_prod_map_map (hf.comp hG).aemeasurable (hg.comp hG).aemeasurable,
    Measure.map_map (hf.prodMk hg) hG, Measure.map_map hf hG, Measure.map_map hg hG]
  rfl

private theorem iIndepFun_path_of_ae_raw {B : Fin N → Ω → Path ℝ}
    {b : Fin N → Time → Ω → ℝ} (hi : iIndepFun (fun i w t => b i t w) P)
    (hB : ∀ᵐ w ∂P, ∀ i t, B i w t = b i t w) : iIndepFun B P := by
  have hc : (ContinuousMap.measurableSpace : MeasurableSpace (Path ℝ)) =
      MeasurableSpace.comap (fun p : Path ℝ => fun t : Time => p t) inferInstance := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_process_pi]
  have hRaw : iIndepFun (fun i w t => B i w t) P := hi.congr (by
    intro i
    exact hB.mono fun _ h => funext fun t => (h i t).symm)
  rw [iIndepFun_iff_iIndep] at hRaw ⊢
  convert hRaw using 2
  rw [hc, MeasurableSpace.comap_comp]
  rfl

set_option maxHeartbeats 1400000 in
/-- The exact `BrownianDrivers` property of the joint path law. The joint
past may include any state adapted to the supplied source filtration. -/
theorem brownianDrivers_jointParticlePathMap [IsProbabilityMeasure P]
    (D : SourceBrownianBasis N Ω P)
    (hi : iIndepFun (fun i w t => D.B i t w) P)
    (hind : ∀ s t : Time, s ≤ t →
      Indep (MeasurableSpace.comap (fun w i => D.B i t w - D.B i s w) inferInstance) (D.filtration s) P)
    (X : Time → Ω → Fin N → ℝ) (hXa : StronglyAdapted D.filtration X)
    (V : Ω → Path (WFin N)) (hV : Measurable V)
    (hVX : ∀ᵐ w ∂P, ∀ t, (V w t).val = X t w)
    (B : Fin N → Ω → Path ℝ) (hB : ∀ i, Measurable (B i))
    (hBD : ∀ᵐ w ∂P, ∀ i t, B i w t = D.B i t w) :
    let G := fun w => (V w, fun i => B i w)
    BrownianDrivers (P.map G)
      (Filtration.natural jointParticleEvaluation (fun t => (measurable_jointParticleEvaluation t).stronglyMeasurable))
      (fun i (p : JointParticlePath N) => p.2 i) := by
  let G : Ω → JointParticlePath N := fun w => (V w, fun i => B i w)
  have hG : Measurable G := hV.prodMk (Measurable.of_eval hB)
  let : IsProbabilityMeasure (P.map G) := (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).mpr inferInstance
  let Y := jointParticleEvaluation (N := N)
  let hY (t : Time) := (measurable_jointParticleEvaluation (N := N) t).stronglyMeasurable
  have hmB (i : Fin N) : Measurable (fun p : JointParticlePath N => p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  refine ⟨?_,hmB,?_,?_,?_⟩
  · intro i t
    exact ((measurable_pi_apply i).comp measurable_snd).comp
      ((Filtration.stronglyAdapted_natural (u := Y) hY) t).measurable
  · have hset : MeasurableSet {p : JointParticlePath N | ∀ i, p.2 i 0 = 0} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => measurableSet_eq_fun
        ((ContinuousMap.measurable_eval 0).comp (hmB i)) measurable_const
    apply (ae_map_iff hG.aemeasurable hset).mpr
    filter_upwards [hBD, ae_all_iff.mpr (fun i => (D.brownian i).eval_zero_ae_eq_zero)] with w hw h0 i
    exact (hw i 0).trans (h0 i)
  · have hsrc := (iIndepFun_path_of_ae_raw hi hBD).map_fun_eq_pi_map (fun i => (hB i).aemeasurable)
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hmB i).aemeasurable)).mpr
    change (P.map G).map Prod.snd = Measure.pi (fun i => (P.map G).map (fun p : JointParticlePath N => p.2 i))
    rw [Measure.map_map measurable_snd hG]
    conv_rhs =>
      enter [1, i]
      rw [Measure.map_map (hmB i) hG]
    exact hsrc
  · intro s t hst
    let Δ (p : JointParticlePath N) (i : Fin N) := p.2 i t - p.2 i s
    have hΔ : Measurable Δ := Measurable.of_eval fun i =>
      ((ContinuousMap.measurable_eval t).comp (hmB i)).sub ((ContinuousMap.measurable_eval s).comp (hmB i))
    constructor
    · intro i
      change (P.map G).map (fun p => Δ p i) = _
      have hEval : Measurable (fun p => Δ p i) := (measurable_pi_apply i).comp hΔ
      rw [Measure.map_map hEval hG]
      have he : (fun p => Δ p i) ∘ G =ᵐ[P] (fun w => D.B i t w - D.B i s w) :=
        hBD.mono fun w h => by change B i w t - B i w s = _; rw [h i t,h i s]
      rw [Measure.map_congr he]
      have hL := ((D.brownian i).hasLaw_sub t s).map_eq
      change P.map (fun w => D.B i t w - D.B i s w) = gaussianReal 0 (nndist t s) at hL
      rw [NNReal.nndist_eq, tsub_eq_zero_of_le hst, max_eq_left (show (0 : Time) ≤ t-s from bot_le)] at hL
      exact hL
    · let I := fun w i => D.B i t w - D.B i s w
      let H (w : Ω) (j : Iic s) := (X j w, fun i => D.B i j w)
      let H' (p : JointParticlePath N) (j : Iic s) := ((p.1 j).val, fun i => p.2 i j)
      have hH : Measurable[D.filtration s] H := by
        rw [measurable_iff_comap_le, MeasurableSpace.comap_process_pi]
        apply iSup_le
        intro j
        have hx : Measurable[D.filtration s] (X j) :=
          ((hXa j).mono (D.filtration.mono j.property)).measurable
        have hb : Measurable[D.filtration s] (fun w i => D.B i j w) := by
          rw [measurable_iff_comap_le, MeasurableSpace.comap_process_pi]
          exact iSup_le fun i => (((D.adapted i j).mono (D.filtration.mono j.property)).measurable).comap_le
        exact (hx.prodMk hb).comap_le
      have hsource : IndepFun I H P := (IndepFun_iff I H P).mpr fun A C hA hC =>
        (Indep_iff _ _ _).mp (hind s t hst) _ _ hA (hH.comap_le C hC)
      have hmap : IndepFun (Δ ∘ G) (H' ∘ G) P := hsource.congr
        (hBD.mono fun w h => funext fun i => by change _ = B i w t - B i w s; rw [h i t,h i s])
        ((hVX.and hBD).mono fun w h => funext fun j => Prod.ext (h.1 j).symm (funext fun i => (h.2 i j).symm))
      have hH' : Measurable H' := Measurable.of_eval fun j =>
        measurableEmbedding_ambientParticleObservation.measurable.comp (measurable_jointParticleEvaluation j)
      have hInd := (indepFun_map_iff hG hΔ hH').mpr hmap
      rw [Filtration.natural_eq_comap]
      change Indep (MeasurableSpace.comap Δ inferInstance) (MeasurableSpace.comap (fun p (j : Iic s) => Y j p) inferInstance) (P.map G)
      have he : MeasurableSpace.comap H' inferInstance =
          MeasurableSpace.comap (fun p (j : Iic s) => Y j p) inferInstance := by
        rw [MeasurableSpace.comap_process_pi, MeasurableSpace.comap_process_pi]
        apply iSup_congr
        intro j
        change MeasurableSpace.comap
          ((fun u : WFin N × (Fin N → ℝ) => (u.1.val, u.2)) ∘ Y j) inferInstance = _
        rw [← MeasurableSpace.comap_comp, measurableEmbedding_ambientParticleObservation.comap_eq]
      exact he ▸ (IndepFun_iff_Indep Δ H' (P.map G)).mp hInd

end ISDE.Finite
