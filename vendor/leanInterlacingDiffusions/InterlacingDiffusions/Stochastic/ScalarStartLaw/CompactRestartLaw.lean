module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CompactKilling
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ExtendStartKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorTransport
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.KillingComparison
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKillingMap
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftStoppedLaw

/-! Exact deterministic restart of the actual compact killed scalar law under
the source regularity (R). -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic.ScalarWeakLaw

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {l u : ℝ} {T : ℝ≥0}

private theorem compact_survival_measurable (S : ℝ≥0 → Ω → ℝ)
    (hSa : StronglyAdapted ℱ S) (hSc : ∀ ω, Continuous (fun r => S r ω))
    (t : ℝ≥0) : MeasurableSet[ℱ t] {ω | t < scalarInteriorExit S l u T ω} := by
  simpa only [compl_ofPred, not_le, WithTop.coe_lt_coe] using
    ((scalarInteriorExit_isStoppingTime ℱ S l u T hSa hSc) t).compl

private theorem map_same_compact_survivors
    {x : ℝ} (R : ScalarDiffusionRegularOn a b I) (hI : Icc l u ⊆ I) (hT : 0 < T)
    (hlx : l < x) (hxu : x < u)
    (S Q : ScalarStoppedPrefixSDE P B hB ℱ hBa hind (fun z => Real.sqrt (2*a z)) b l u x T)
    (CS CQ : ℝ≥0) (hCS : ∀ᵐ ω ∂P, ∀ t, ‖S.noise t ω‖ ≤ (CS : ℝ))
    (hCQ : ∀ᵐ ω ∂P, ∀ t, ‖Q.noise t ω‖ ≤ (CQ : ℝ)) (r : Ω → ℝ≥0) (hr : Measurable r)
    (D : Set Ω) (hD : MeasurableSet D) :
    Measure.map (fun ω => S.path (r ω) ω)
        (P.restrict (D ∩ {ω | r ω < scalarInteriorExit S.path l u T ω})) =
      Measure.map (fun ω => Q.path (r ω) ω)
        (P.restrict (D ∩ {ω | r ω < scalarInteriorExit Q.path l u T ω})) := by
  have hs := S.nested_consistent_of_regular hB ℱ hBa hind R le_rfl hxu hlx le_rfl hI hT hT le_rfl
    Q CS CQ hCS hCQ
  have hq := Q.nested_consistent_of_regular hB ℱ hBa hind R le_rfl hxu hlx le_rfl hI hT hT le_rfl
    S CQ CS hCQ hCS
  have he : (D ∩ {ω | r ω < scalarInteriorExit S.path l u T ω}) =ᵐ[P]
      (D ∩ {ω | r ω < scalarInteriorExit Q.path l u T ω}) := by
    filter_upwards [hs,hq] with ω hS hQ
    change (_ ∧ r ω < scalarInteriorExit S.path l u T ω) =
      (_ ∧ r ω < scalarInteriorExit Q.path l u T ω)
    rw [le_antisymm hS.1 hQ.1]
  have hτ : Measurable (scalarInteriorExit S.path l u T) :=
    stopping_time_nnreal_measurable S.exit_isStoppingTime
  rw [← Measure.restrict_congr_set he]
  apply Measure.map_congr
  apply (ae_restrict_iff' (hD.inter (measurableSet_lt hr hτ))).mpr
  filter_upwards [hs] with ω hw h
  exact hw.2 (r ω) h.2.le

/-- Both restart proofs use the same transport on the exact event where the
original source clock has survived. -/
private theorem compact_restart_of_global
    (F : CompactScalarKernelFamily a b l u T hB ℱ hBa hind)
    (R : ScalarDiffusionRegularOn a b I) (hI : Icc l u ⊆ I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (x : Ioo l u) (r : Ω → ℝ≥0) (hr : Measurable r) (t : ℝ≥0) (hT : 0 < T)
    (Past : Set Ω → Prop)
    (hPast : ∀ A, Past A → MeasurableSet A)
    (hInter : ∀ {A D}, Past A → Past D → Past (A ∩ D))
    (hSurv : ∀ (X : ℝ≥0 → Ω → ℝ), StronglyAdapted ℱ X →
      (∀ ω, Continuous (fun v => X v ω)) → Past {ω | r ω < scalarInteriorExit X l u T ω})
    (hGlobal : ∀ {σ : ℝ → ℝ} {L C : ℝ≥0} (hσ : LipschitzWith L σ)
      (_hσb : ∀ z, ‖σ z‖ ≤ (C : ℝ))
      (Z : ∀ z, GlobalScalarSolution P B hB ℱ hBa hind σ hσ.continuous z)
      (z : ℝ) {A : Set Ω}, Past A →
        Measure.map (fun ω v => (Z z).path (r ω+v) ω) (P.restrict A) =
          (Measure.map (fun ω => (Z z).path (r ω) ω) (P.restrict A)).bind
            (fun y => Measure.map (fun ω v => (Z y).path v ω) P))
    {D : Set Ω} (hD : Past D) (hcap : ∀ ω ∈ D, r ω+t < T) :
    Measure.map (fun ω => (F.stopped x).path (r ω+t) ω) (P.restrict (D ∩ {ω |
      r ω+t < scalarInteriorExit (F.stopped x).path l u T ω})) =
      (Measure.map (fun ω => (F.stopped x).path (r ω) ω) (P.restrict (D ∩ {ω |
        r ω < scalarInteriorExit (F.stopped x).path l u T ω}))).bind
        (fun y => extendStartKernel measurableSet_Ioo F.kernel (y,t)) := by
  have hlu := x.property.1.trans x.property.2
  have hlI := hI (left_mem_Icc.mpr hlu.le)
  have huI := hI (right_mem_Icc.mpr hlu.le)
  have hxI := hI ⟨x.property.1.le,x.property.2.le⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (R.isOpen.mem_nhds hlI)
  obtain ⟨δ, hδ, hball'⟩ := Metric.mem_nhds_iff.mp (R.isOpen.mem_nhds huI)
  let L := l - ε/2
  let U := u + δ/2
  have hLl : L < l := by dsimp [L]; linarith
  have huU : u < U := by dsimp [U]; linarith
  have hLI : L ∈ I := hball (by
    rw [Metric.mem_ball,Real.dist_eq]
    dsimp [L]
    rw [abs_of_nonpos (by linarith)]
    linarith)
  have hUI : U ∈ I := hball' (by
    rw [Metric.mem_ball,Real.dist_eq]
    dsimp [U]
    rw [abs_of_nonneg (by linarith)]
    linarith)
  have hLU := hLl.trans (hlu.trans huU)
  have hII : Icc L U ⊆ I := (ordConnected_iff.mp R.ordConnected) L hLI U hUI hLU.le
  obtain ⟨M⟩ := exists_regular_scale_model R L U x.val hLU hII hxI
  let p := scalarScalePrimitive a b x.val 1
  let Z (q : ℝ) := (exists_global_scalar_bounded hB ℱ hBa hind hnull
    M.noise M.L M.D M.lip M.bound q).some
  have hModel (y : Ioo l u) := M.toStoppedAtAnchor R L l y.val u U x.val hxI
    hLl y.property.1 y.property.2 huU hII T hT (Z (p y.val))
  choose S hPath hClock C hC using hModel
  have hD' : MeasurableSet D := hPast D hD
  have hCompare (y : Ioo l u) (v : Ω → ℝ≥0) (hv : Measurable v)
      (A : Set Ω) (hA : MeasurableSet A) :=
    map_same_compact_survivors R hI hT y.property.1 y.property.2 (F.stopped y) (S y)
      (F.cap y) (C y) (F.bounded y) (hC y) v hv A hA
  rw [hCompare x (fun ω => r ω+t) (hr.add measurable_const) D hD', hCompare x r hr D hD']
  let A := D ∩ {ω | r ω < scalarInteriorExit (S x).path l u T ω}
  have hA : Past A := hInter hD (hSurv (S x).path (S x).adapted (S x).continuous_path)
  have hAm : MeasurableSet A := hPast A hA
  let η := fun ω => (Z (p x.val)).path (r ω) ω
  let UPath := fun v ω => (Z (p x.val)).path (r ω+v) ω
  have hZ (q : ℝ) (v : ℝ≥0) : Measurable ((Z q).path v) :=
    (((Z q).adapted v).mono (ℱ.le v)).measurable
  have hU (v : ℝ≥0) : Measurable (UPath v) :=
    measurable_scalar_observation _ (hZ _) (Z _).continuous_path _ (hr.add measurable_const)
  have hηm : Measurable η := measurable_scalar_observation _ (hZ _) (Z _).continuous_path r hr
  have hK := measurable_globalScalarSolution_pathLaw M.lip Z
  let H (q : ℝ) := Measure.map (M.inverse ∘ (Z q).path t) (P.restrict {ω |
    t < scalarInteriorExit (fun r => M.inverse ∘ (Z q).path r) l u T ω})
  have hMapped : Measurable (fun q => Measure.map (fun ω r => M.inverse ((Z q).path r ω)) P) := by
    let m : RealPath → RealPath := fun w r => M.inverse (w r)
    have hm : Measurable m := Measurable.of_eval
      (fun r => M.smooth.continuous.measurable.comp (measurable_pi_apply r))
    simp_rw [show ∀ q, Measure.map (fun ω r => M.inverse ((Z q).path r ω)) P =
        Measure.map m (Measure.map (fun ω r => (Z q).path r ω) P) from
      fun q => (Measure.map_map hm (Measurable.of_eval (hZ q))).symm]
    exact (Measure.measurable_map m hm).comp hK
  have hHm : Measurable H := (measurable_compact_killed_law_of_pathLaw _
    (fun q r => M.smooth.continuous.measurable.comp (hZ q r))
    (fun q => ae_of_all _ (fun ω => M.smooth.continuous.comp ((Z q).continuous_path ω)))
    hMapped l u T).comp (measurable_id.prodMk measurable_const)
  let E (y : ℝ) := extendStartKernel measurableSet_Ioo F.kernel (y,t)
  have hEm : Measurable E :=
    (extendStartKernel measurableSet_Ioo F.kernel).measurable.comp (measurable_id.prodMk measurable_const)
  have hL := hGlobal M.lip M.bound Z (p x.val) hA
  have hShift := map_compact_survivors_eq_bind_of_pathLaw
    (fun q => (Z q).path) hZ (fun q => (Z q).continuous_path) hK
    UPath hU
    (fun ω => ((Z (p x.val)).continuous_path ω).comp (continuous_const.add continuous_id))
    η hL M.inverse M.smooth.continuous l u T t
  have hEvent : A ∩ {ω | t < scalarInteriorExit (fun v => M.inverse ∘ UPath v) l u T ω} =
      D ∩ {ω | r ω+t < scalarInteriorExit (S x).path l u T ω} := by
    ext ω
    have he := scalarInteriorExit_survives_timeShift_iff (S x).path l u T (r ω) t ω
      ((S x).continuous_path ω)
    change (ω ∈ D ∧ r ω < scalarInteriorExit (S x).path l u T ω) ∧ _ ↔
      ω ∈ D ∧ r ω+t < scalarInteriorExit (S x).path l u T ω
    constructor
    · rintro ⟨⟨hDω,hAlive⟩,hShiftω⟩
      have hR : t < T-r ω := lt_tsub_iff_left.mpr (hcap ω hDω)
      have ht : t < T := (le_add_of_nonneg_left (r ω).coe_nonneg).trans_lt (hcap ω hDω)
      have hC := scalarInteriorExit_survival_eq_of_lt_caps (fun v => (S x).path (r ω+v))
        l u ht hR ω (((S x).continuous_path ω).comp (continuous_const.add continuous_id))
      refine ⟨hDω,he.mpr ⟨hAlive,hC.mp ?_⟩⟩
      rw [hPath x]
      exact hShiftω
    · rintro ⟨hDω,hWhole⟩
      have hR : t < T-r ω := lt_tsub_iff_left.mpr (hcap ω hDω)
      have ht : t < T := (le_add_of_nonneg_left (r ω).coe_nonneg).trans_lt (hcap ω hDω)
      have hC := scalarInteriorExit_survival_eq_of_lt_caps (fun v => (S x).path (r ω+v))
        l u ht hR ω (((S x).continuous_path ω).comp (continuous_const.add continuous_id))
      refine ⟨⟨hDω,(he.mp hWhole).1⟩,?_⟩
      have h := hC.mpr (he.mp hWhole).2
      rw [hPath x] at h
      exact h
  have hObs (v : Ω → ℝ≥0) : (fun ω => (S x).path (v ω) ω) =
      M.inverse ∘ (fun ω => (Z (p x.val)).path (v ω) ω) := by
    rw [hPath x]
    rfl
  rw [hEvent] at hShift
  rw [hObs (fun ω => r ω+t), hObs r]
  change _ = (Measure.map (M.inverse ∘ η) (P.restrict A)).bind E
  refine hShift.trans ?_
  rw [← Measure.map_map M.smooth.continuous.measurable hηm,
    Measure.bind_map M.smooth.continuous.measurable.aemeasurable hEm.aemeasurable]
  change (Measure.map η (P.restrict A)).bind H =
    (Measure.map η (P.restrict A)).bind (E ∘ M.inverse)
  rw [Measure.bind_map hηm.aemeasurable hHm.aemeasurable,
    Measure.bind_map hηm.aemeasurable (hEm.comp M.smooth.continuous.measurable).aemeasurable]
  apply Measure.bind_congr_right
  filter_upwards [ae_restrict_mem hAm] with ω hω
  have hStrict : r ω < scalarInteriorExit (S x).path l u T ω := hω.2
  let y := (S x).path (r ω) ω
  have hy : y ∈ Ioo l u := by
    have hr := boundedClosedExitTime_before (scalarInteriorSensor (S x).path l u) T ω (r ω) hStrict
    change 0 < min (y-l) (u-y) at hr
    exact ⟨sub_pos.mp (lt_min_iff.mp hr).1, sub_pos.mp (lt_min_iff.mp hr).2⟩
  have hp := R.scalePrimitive_strictMonoOn hxI (by norm_num : (0:ℝ)<1)
  have hη : η ω ∈ Icc (p L) (p U) := by
    have hr := boundedClosedExitTime_before (scalarInteriorSensor (Z (p x.val)).path (p l) (p u))
      T ω (r ω) (by
        change r ω < scalarInteriorExit (Z (p x.val)).path
          (scalarScalePrimitive a b x.val 1 l) (scalarScalePrimitive a b x.val 1 u) T ω
        rw [hClock x ω]
        exact hStrict)
    change 0 < min (η ω-p l) (p u-η ω) at hr
    exact ⟨(hp hLI hlI hLl).le.trans (sub_pos.mp (lt_min_iff.mp hr).1).le,
      (sub_pos.mp (lt_min_iff.mp hr).2).le.trans (hp huI hUI huU).le⟩
  have hηI : η ω ∈ p '' I := by
    have hi : Icc (p L) (p U) ⊆ p '' I := by
      rw [← R.scalePrimitive_image_segment hxI (by norm_num : (0:ℝ)<1) hLU.le hII]
      exact image_mono hII
    exact hi hη
  have hyEq : M.inverse (η ω) = y := (congrFun (hObs r) ω).symm
  have hpy : p y = η ω := by
    rw [← hyEq, (M.inverse_eq _ hη).self_of_nhds]
    exact ScalarDiffusionRegularOn.scale_scaleInverse hηI
  let y' : Ioo l u := ⟨y,hy⟩
  change H (η ω) = E (M.inverse (η ω))
  rw [hyEq, ← hpy]
  change H (p y'.val) = extendStartKernel measurableSet_Ioo F.kernel (y'.val,t)
  rw [extendStartKernel_apply_of_mem _ _ _ y'.property, F.kernel_apply]
  have hEq := hCompare y' (fun _ => t) measurable_const univ MeasurableSet.univ
  simp only [univ_inter] at hEq
  change _ = Measure.map ((F.stopped y').path t) _
  rw [hEq]
  dsimp only [H]
  rw [hPath y']
  rfl

/-- Conditional on any event at time `s`, the terminal compact killed law
restarts from the actual surviving state at that time. The observation
time `s+t` lies below the auxiliary deterministic cap. -/
theorem CompactScalarKernelFamily.restart_of_regular
    (F : CompactScalarKernelFamily a b l u T hB ℱ hBa hind)
    (R : ScalarDiffusionRegularOn a b I) (hI : Icc l u ⊆ I)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (x : Ioo l u) (s t : ℝ≥0) (hst : s+t < T) {D : Set Ω} (hD : MeasurableSet[ℱ s] D) :
    Measure.map ((F.stopped x).path (s+t)) (P.restrict (D ∩ {ω |
      s+t < scalarInteriorExit (F.stopped x).path l u T ω})) =
      (Measure.map ((F.stopped x).path s) (P.restrict (D ∩ {ω |
        s < scalarInteriorExit (F.stopped x).path l u T ω}))).bind
        (fun y => extendStartKernel measurableSet_Ioo F.kernel (y,t)) :=
  compact_restart_of_global F R hI hnull x (fun _ => s) measurable_const t
    (bot_le.trans_lt hst) (@MeasurableSet Ω (ℱ s)) (ℱ.le s)
    (fun h₁ h₂ => h₁.inter h₂)
    (fun X hXa hXc => compact_survival_measurable X hXa hXc s)
    (fun hσ hσb Z z _ hA => globalScalarSolution_future_pathLaw_eq_bind hσ hσb hnull Z z s hA)
    hD (fun _ _ => hst)

/-- The actual compact killed law restarts at a finite stopping time on
each stopped event whose terminal observation is below the deterministic cap. -/
theorem CompactScalarKernelFamily.restart_of_finite_stoppingTime
    (F : CompactScalarKernelFamily a b l u T hB ℱ hBa hind)
    (R : ScalarDiffusionRegularOn a b I) (hI : Icc l u ⊆ I)
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (x : Ioo l u) {r : Ω → ℝ≥0} (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)))
    (t : ℝ≥0) {D : Set Ω} (hD : MeasurableSet[hr.measurableSpace] D)
    (hcap : ∀ ω ∈ D, r ω+t < T) :
    Measure.map (fun ω => (F.stopped x).path (r ω+t) ω) (P.restrict (D ∩ {ω |
      r ω+t < scalarInteriorExit (F.stopped x).path l u T ω})) =
      (Measure.map (fun ω => (F.stopped x).path (r ω) ω) (P.restrict (D ∩ {ω |
        r ω < scalarInteriorExit (F.stopped x).path l u T ω}))).bind
        (fun y => extendStartKernel measurableSet_Ioo F.kernel (y,t)) := by
  by_cases hDn : D.Nonempty
  · obtain ⟨ω,hω⟩ := hDn
    have hT : 0 < T := bot_le.trans_lt (hcap ω hω)
    have hrm : Measurable r := stopping_time_nnreal_measurable hr
    refine compact_restart_of_global F R hI (fun N _ hN => hNull N hN) x r hrm t hT
      (@MeasurableSet Ω hr.measurableSpace) hr.measurableSpace_le
      (fun h₁ h₂ => h₁.inter h₂) ?_ ?_ hD hcap
    · intro X hXa hXc
      have hτ := scalarInteriorExit_isStoppingTime ℱ X l u T hXa hXc
      simpa only [compl_ofPred, not_le, WithTop.coe_lt_coe] using (hτ.measurableSet_stopping_time_le hr).compl
    · intro σ L C hσ hσb Z z A hA
      exact globalScalarSolution_stoppedFuture_pathLaw_eq_bind hσ hσb hNull Z z hr hA
  · simp [Set.not_nonempty_iff_eq_empty.mp hDn]

end InterlacingDiffusions.Stochastic.ScalarStartLaw
