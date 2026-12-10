module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorAbsorbedKernel

/-! Whole-path conservative restart of compact absorbed coordinates. A
coordinate already absorbed is kept fixed and still contributes its atom. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic.ScalarWeakLaw

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] {B : ι → ℝ≥0 → Ω → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}
  {σ : ℝ → ℝ} {L C : ℝ≥0}
  (hσ : LipschitzWith L σ)
  (Z : ∀ i x, GlobalScalarSolution P (B i) (hB i) ℱ (hBa i) (hind i) σ hσ.continuous x)
  (l u : ℝ)

private def resetAbsorbedFuture (l u : ℝ)
    (q : (ι → ℝ) × (ι → ContinuousMap ℝ≥0 ℝ)) (i : ι) : ContinuousMap ℝ≥0 ℝ := by
  classical
  exact if q.1 i ∈ Ioo l u then compactAbsorbContinuousPath l u (q.2 i)
    else ContinuousMap.const _ (q.1 i)

omit [Fintype ι] in
private theorem resetAbsorbedFuture_measurable (l u : ℝ) :
    Measurable (resetAbsorbedFuture (ι := ι) l u) := by
  classical
  apply Measurable.of_eval
  intro i
  have hY : Measurable (fun q : (ι → ℝ) × (ι → ContinuousMap ℝ≥0 ℝ) => q.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hW : Measurable (fun q : (ι → ℝ) × (ι → ContinuousMap ℝ≥0 ℝ) => q.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hC : Measurable (fun q : (ι → ℝ) × (ι → ContinuousMap ℝ≥0 ℝ) =>
      (ContinuousMap.const ℝ≥0 (q.1 i) : ContinuousMap ℝ≥0 ℝ)) :=
    ContinuousMap.measurable_iff_eval.mpr fun _ => hY
  exact Measurable.ite (hY measurableSet_Ioo) ((measurable_compactAbsorbContinuousPath l u).comp hW) hC

private theorem resetAbsorbedFuture_map_eq
    (y z : ι → ℝ) (hyz : ∀ i, z i ∈ Ioo l u → y i = z i) :
    Measure.map (fun w => resetAbsorbedFuture l u (z,w))
        (globalScalarJointContinuousPathKernel hσ Z y) =
      globalScalarAbsorbedJointKernel hσ Z l u z := by
  classical
  have hM : Measurable (fun w => resetAbsorbedFuture l u (z,w)) :=
    (resetAbsorbedFuture_measurable l u).comp measurable_prodMk_left
  rw [globalScalarJointContinuousPathKernel_apply, globalScalarAbsorbedJointKernel_apply,
    Measure.map_map hM (globalScalarJointContinuousPath_measurable hσ Z y)]
  congr 1
  funext ω i
  ext t
  by_cases hz : z i ∈ Ioo l u
  · change (resetAbsorbedFuture l u (z, globalScalarJointContinuousPath hσ Z y ω) i) t =
      globalScalarAbsorbedPath hσ Z l u i (z i) t ω
    rw [resetAbsorbedFuture, ite_eq_left hz]
    change (compactAbsorbContinuousPath l u ((Z i (y i)).continuousPath ω)) t = _
    rw [hyz i hz]
    rfl
  · change (resetAbsorbedFuture l u (z, globalScalarJointContinuousPath hσ Z y ω) i) t =
      globalScalarAbsorbedPath hσ Z l u i (z i) t ω
    rw [resetAbsorbedFuture, ite_eq_right hz, ContinuousMap.const_apply]
    have hInit := (Z i (z i)).initial ω
    have hNot : (Z i (z i)).path 0 ω ∉ Ioo l u := hInit.symm ▸ hz
    rw [globalScalarAbsorbedPath,
      compactAbsorb_eq_initial_of_notMem _ _ _ ω hNot t, hInit]

/-- The actual future absorbed coordinate paths after a supplied clock. -/
def globalScalarAbsorbedFuturePath (x : ι → ℝ) (r : Ω → ℝ≥0) (ω : Ω)
    (i : ι) : ContinuousMap ℝ≥0 ℝ :=
  ⟨fun t => globalScalarAbsorbedPath hσ Z l u i (x i) (r ω+t) ω,
    (globalScalarAbsorbedPath_continuous hσ Z l u i (x i) ω).comp
      (continuous_const.add continuous_id)⟩

omit [Fintype ι] in
theorem globalScalarAbsorbedStoppedValue_measurable
    (x : ι → ℝ) {r : Ω → ℝ≥0}
    (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0))) :
    Measurable[hr.measurableSpace] (fun ω i => globalScalarAbsorbedPath hσ Z l u i (x i) (r ω) ω) := by
  let : MeasurableSpace Ω := hr.measurableSpace
  apply Measurable.of_eval
  intro i
  let X := globalScalarAbsorbedPath hσ Z l u i (x i)
  rw [← stoppedShiftFiltration_zero hr]
  have h := stoppedShiftIntegrand_adapted_of_progressive X
    ((globalScalarAbsorbedPath_stronglyAdapted hσ Z l u i (x i)).isStronglyProgressive_of_continuous
      (globalScalarAbsorbedPath_continuous hσ Z l u i (x i))) hr 0
  have he : stoppedShiftIntegrand X r 0 = fun ω => X (r ω) ω := by
    funext ω
    simp only [stoppedShiftIntegrand, add_zero]
  change Measurable[(stoppedShiftFiltration ℱ r hr) 0] (fun ω => X (r ω) ω)
  rw [← he]
  exact h.measurable

variable (hσb : ∀ z, ‖σ z‖ ≤ (C : ℝ))
  (hPaths : iIndepFun (fun i ω t => B i t ω) P)
  (hVector : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω i => B i t ω - B i s ω) inferInstance) (ℱ s) P)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)

include hσb hPaths hVector hNull

/-- Exact joint conditional law for continuously absorbed trajectories at a
bounded stopping time, with any stopped parameter retained. The restart
state is the actual absorbed state, and each endpoint remains a point mass. -/
theorem globalScalarAbsorbedFuturePath_parameter_law
    {H : Type*} [MeasurableSpace H] (x : ι → ℝ) {r : Ω → ℝ≥0}
    (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hCap : ∀ᵐ ω ∂P, r ω ≤ T)
    (v : Ω → H) (hv : Measurable[hr.measurableSpace] v)
    {A : Set Ω} (hA : MeasurableSet[hr.measurableSpace] A) :
    Measure.map (fun ω => (v ω, globalScalarAbsorbedFuturePath hσ Z l u x r ω)) (P.restrict A) =
      (Measure.map (fun ω => (v ω, fun i => globalScalarAbsorbedPath hσ Z l u i (x i) (r ω) ω))
        (P.restrict A)).bind ((Kernel.id : Kernel H H) ∥ₖ globalScalarAbsorbedJointKernel hσ Z l u) := by
  classical
  let y (ω : Ω) (i : ι) := (Z i (x i)).path (r ω) ω
  let z (ω : Ω) (i : ι) := globalScalarAbsorbedPath hσ Z l u i (x i) (r ω) ω
  let v' := fun ω => (v ω,z ω)
  let W := globalScalarStoppedFuturePath hσ Z x r
  let K := globalScalarJointContinuousPathKernel hσ Z
  let K' : Kernel ((H × (ι → ℝ)) × (ι → ℝ)) ((H × (ι → ℝ)) × (ι → ContinuousMap ℝ≥0 ℝ)) :=
    (Kernel.id : Kernel (H × (ι → ℝ)) (H × (ι → ℝ))) ∥ₖ K
  let KA : Kernel (H × (ι → ℝ)) (H × (ι → ContinuousMap ℝ≥0 ℝ)) :=
    (Kernel.id : Kernel H H) ∥ₖ globalScalarAbsorbedJointKernel hσ Z l u
  let G (q : (H × (ι → ℝ)) × (ι → ContinuousMap ℝ≥0 ℝ)) :=
    (q.1.1, resetAbsorbedFuture l u (q.1.2,q.2))
  have hz₀ : Measurable[hr.measurableSpace] z :=
    globalScalarAbsorbedStoppedValue_measurable hσ Z l u x hr
  have hv' : Measurable[hr.measurableSpace] v' := hv.prodMk hz₀
  have hW : Measurable W := globalScalarStoppedFuturePath_measurable hσ Z x hr
  have hy : Measurable y := by
    apply Measurable.of_eval
    intro i
    have he : Measurable (fun ω => W ω i 0) :=
      (ContinuousMap.measurable_eval 0).comp ((measurable_pi_apply i).comp hW)
    simpa only [W,y,globalScalarStoppedFuturePath_apply, add_zero] using he
  have hG : Measurable G := (measurable_fst.comp measurable_fst).prodMk
    ((resetAbsorbedFuture_measurable l u).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hAdapt : Measurable (fun ω => (v' ω,W ω)) :=
    (hv'.mono hr.measurableSpace_le le_rfl).prodMk hW
  have hLaw : Measure.map (fun ω => (v' ω,W ω)) (P.restrict A) =
      (Measure.map (fun ω => (v' ω,y ω)) (P.restrict A)).bind K' :=
    globalScalarStoppedFuturePath_parameter_law hσ Z hσb hPaths hVector hNull x hr T hCap v' hv' hA
  have hPath : (fun ω => (v ω, globalScalarAbsorbedFuturePath hσ Z l u x r ω)) =
      G ∘ (fun ω => (v' ω,W ω)) := by
    funext ω
    refine Prod.ext ?_ ?_
    · rfl
    ext i t
    change compactAbsorb (Z i (x i)).path l u (r ω+t) ω =
      resetAbsorbedFuture l u (z ω,W ω) i t
    rw [compactAbsorb_timeShift _ _ _ _ _ ω ((Z i (x i)).continuous_path ω)]
    change (if z ω i ∈ Ioo l u then _ else z ω i) = _
    by_cases hs : z ω i ∈ Ioo l u
    · rw [ite_eq_left hs, resetAbsorbedFuture, ite_eq_left hs]
      exact compactAbsorb_congr_sample (fun s ω' => (Z i (x i)).path (r ω+s) ω')
        (fun s (w : ContinuousMap ℝ≥0 ℝ) => w s) ω (W ω i) (fun _ => rfl) l u t
    · rw [ite_eq_right hs, resetAbsorbedFuture, ite_eq_right hs, ContinuousMap.const_apply]
  have hStep (ω : Ω) : Measure.map G (K' (v' ω,y ω)) = KA (v' ω) := by
    let R := fun w : ι → ContinuousMap ℝ≥0 ℝ => resetAbsorbedFuture l u (z ω,w)
    have hR : Measurable R := (resetAbsorbedFuture_measurable l u).comp measurable_prodMk_left
    have hReset := resetAbsorbedFuture_map_eq hσ Z l u (y ω) (z ω) (fun i hi =>
      (compactAbsorb_eq_eval_of_mem (Z i (x i)).path l u (r ω) ω
        ((Z i (x i)).continuous_path ω) hi).symm)
    rw [show K' (v' ω,y ω) = (Measure.dirac (v' ω)).prod (K (y ω)) by
      simp only [K',Kernel.parallelComp_apply,Kernel.id_apply],
      show KA (v' ω) =
          (Measure.dirac (v ω)).prod (globalScalarAbsorbedJointKernel hσ Z l u (z ω)) by
        simp only [KA,Kernel.parallelComp_apply,Kernel.id_apply,v'],
      Measure.dirac_prod, Measure.dirac_prod,
      Measure.map_map hG measurable_prodMk_left, ← hReset,
      Measure.map_map measurable_prodMk_left hR]
    rfl
  rw [hPath, ← Measure.map_map hG hAdapt, hLaw,
    Measure.map_bind K'.measurable.aemeasurable hG.aemeasurable]
  change _ = (Measure.map v' (P.restrict A)).bind KA
  have hML : Measurable (fun a => Measure.map G (K' a)) :=
    (Measure.measurable_map G hG).comp K'.measurable
  rw [Measure.bind_map ((hv'.mono hr.measurableSpace_le le_rfl).prodMk hy).aemeasurable
      hML.aemeasurable,
    Measure.bind_map (hv'.mono hr.measurableSpace_le le_rfl).aemeasurable KA.measurable.aemeasurable]
  exact congrArg (fun f => (P.restrict A).bind f) (funext hStep)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
