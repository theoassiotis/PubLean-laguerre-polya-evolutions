module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeKilling
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ExtendStartKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeLimit
public import InterlacingDiffusions.Analysis.ScalarDiffusionLifetimeTrace

/-! The literal interior-lifetime restart identity follows by exhausting the
actual surviving compact prefixes on their common Brownian basis. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open InterlacingDiffusions.Stochastic

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind) (R : ScalarDiffusionRegularOn a b I)

/-- The killed kernel is supported in the open state interval at all times. -/
theorem kernel_compl_eq_zero (x : I) (t : ℝ≥0) : F.kernel R (x,t) Iᶜ = 0 := by
  let X := F.interior x
  have hXm : Measurable (X.path t) := ((X.path_adapted t).mono (ℱ.le t)).measurable
  rw [F.kernel_apply R, ScalarInteriorFamily.killedLaw,
    Measure.map_apply hXm R.isOpen.measurableSet.compl,
    Measure.restrict_apply (hXm R.isOpen.measurableSet.compl)]
  apply ae_eq_empty.mp
  filter_upwards [X.path_mem_before_lifetime] with ω hω
  simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_ofPred_eq, mem_empty_iff_false]
  exact eq_false (fun h => h.1 (hω t h.2))

private def stageExtendedKernel (n : ℕ) : Kernel (ℝ × ℝ≥0) ℝ :=
  extendStartKernel measurableSet_Ioo (F.stages n).kernel

include R in
private theorem stageExtendedKernel_monotone : Monotone (F.stageExtendedKernel) := by
  intro n m hnm q
  change F.stageExtendedKernel n q ≤ F.stageExtendedKernel m q
  by_cases hq : q.1 ∈ Ioo (E.lower n) (E.upper n)
  · have hqm := stage_inside hnm hq
    rw [stageExtendedKernel, stageExtendedKernel,
      extendStartKernel_apply_of_mem measurableSet_Ioo _ q hq,
      extendStartKernel_apply_of_mem measurableSet_Ioo _ q hqm,
      CompactScalarKernelFamily.kernel_apply, CompactScalarKernelFamily.kernel_apply]
    exact killedLaw_mono_of_nested R (E.lower_antitone hnm) hq.2 hq.1
      (E.upper_monotone hnm) (E.inside m) (scalarInteriorHorizon_pos n)
      (scalarInteriorHorizon_pos m) (scalarInteriorHorizon_monotone hnm)
      ((F.stages n).stopped ⟨q.1,hq⟩) ((F.stages m).stopped ⟨q.1,hqm⟩)
      ((F.stages n).cap ⟨q.1,hq⟩) ((F.stages m).cap ⟨q.1,hqm⟩)
      ((F.stages n).bounded ⟨q.1,hq⟩) ((F.stages m).bounded ⟨q.1,hqm⟩) q.2
  · rw [stageExtendedKernel, extendStartKernel_apply_of_notMem measurableSet_Ioo _ q hq]
    exact bot_le

private theorem realStartKernel_apply_eq_iSup_stageExtendedKernel
    (q : ℝ × ℝ≥0) {D : Set ℝ} (hD : MeasurableSet D) :
    F.realStartKernel R q D = ⨆ n, F.stageExtendedKernel n q D := by
  by_cases hq : q.1 ∈ I
  · rw [F.realStartKernel_apply_of_mem R q hq]
    let x : I := ⟨q.1,hq⟩
    rw [killedLaw_eq_iSup_stageLaw E F.stages R x _ (mem_startingStage E x) (F.interior x) q.2 hD]
    apply iSup_congr
    intro n
    by_cases hn : q.1 ∈ Ioo (E.lower n) (E.upper n)
    · rw [stageExtendedKernel, extendStartKernel_apply_of_mem measurableSet_Ioo _ q hn]
      simp [stageLaw, x, hn]
    · rw [stageExtendedKernel, extendStartKernel_apply_of_notMem measurableSet_Ioo _ q hn]
      simp [stageLaw, x, hn]
  · rw [F.realStartKernel_apply_of_notMem R q hq]
    have hstage (n : ℕ) : F.stageExtendedKernel n q = 0 :=
      extendStartKernel_apply_of_notMem measurableSet_Ioo _ q
        (fun hn => hq (E.inside n ⟨hn.1.le,hn.2.le⟩))
    simp [hstage]

include R in
private theorem stage_path_eq (x : I) (n : ℕ) (hn : startingStage E x ≤ n) :
    let z : Ioo (E.lower n) (E.upper n) := ⟨x.val,stage_inside hn (mem_startingStage E x)⟩
    let S := (F.stages n).stopped z
    let X := F.interior x
    ∀ᵐ ω ∂P, scalarInteriorExit S.path (E.lower n) (E.upper n) (scalarInteriorHorizon n) ω =
      X.clock n ω ∧ ∀ t, t ≤ X.clock n ω → S.path t ω = X.path t ω := by
  let X := F.interior x
  let E' := exhaustionAtStart E (startingStage E x) (mem_startingStage E x)
  let z : Ioo (E.lower n) (E.upper n) := ⟨x.val,stage_inside hn (mem_startingStage E x)⟩
  let S := (F.stages n).stopped z
  have hl : E'.lower n = E.lower n := by simp [E', exhaustionAtStart, max_eq_left hn]
  have hu : E'.upper n = E.upper n := by simp [E', exhaustionAtStart, max_eq_left hn]
  have hSX := ScalarStoppedPrefixSDE.nested_consistent_of_regular hB ℱ hBa hind R
    hl.le z.property.2 z.property.1 hu.ge (E'.inside n) (scalarInteriorHorizon_pos n)
    (scalarInteriorHorizon_pos n) le_rfl S (X.prefix_data n)
    ((F.stages n).cap z) (X.noise_cap n) ((F.stages n).bounded z) (X.noise_bound n)
  have hXS := ScalarStoppedPrefixSDE.nested_consistent_of_regular hB ℱ hBa hind R
    hl.ge (E'.upper_initial n) (E'.lower_initial n) hu.le (E.inside n) (scalarInteriorHorizon_pos n)
    (scalarInteriorHorizon_pos n) le_rfl (X.prefix_data n) S
    (X.noise_cap n) ((F.stages n).cap z) (X.noise_bound n) ((F.stages n).bounded z)
  filter_upwards [hSX,hXS,X.path_prefix] with ω hSX hXS hp
  exact ⟨le_antisymm hSX.1 hXS.1, fun t ht => (hXS.2 t ht).symm.trans (hp n t ht).symm⟩

/-- Exhaust an already-proved compact restart for a finite measurable observation
clock. The stage event includes the condition that its cap exceeds the terminal
observation time. The application supplies the compact restart theorem. -/
private theorem restart_of_compact_at_measurable_time
    (x : I) (r : Ω → ℝ≥0) (hr : Measurable r) (t : ℝ≥0) {A : Set Ω} (hA : MeasurableSet A)
    (hCompact : ∀ n (z : Ioo (E.lower n) (E.upper n)),
      let S := (F.stages n).stopped z
      let D := A ∩ {ω | r ω + t < scalarInteriorHorizon n}
      Measure.map (fun ω => S.path (r ω + t) ω) (P.restrict (D ∩
        {ω | r ω + t < scalarInteriorExit S.path (E.lower n) (E.upper n) (scalarInteriorHorizon n) ω})) =
        (Measure.map (fun ω => S.path (r ω) ω) (P.restrict (D ∩
          {ω | r ω < scalarInteriorExit S.path (E.lower n) (E.upper n) (scalarInteriorHorizon n) ω}))).bind
          (fun y => extendStartKernel measurableSet_Ioo (F.stages n).kernel (y,t))) :
    let X := F.interior x
    Measure.map (fun ω => X.path (r ω + t) ω) (P.restrict (A ∩
      {ω | ((r ω + t : ℝ≥0) : WithTop ℝ≥0) < X.lifetime ω})) =
      (Measure.map (fun ω => X.path (r ω) ω) (P.restrict (A ∩
        {ω | (r ω : WithTop ℝ≥0) < X.lifetime ω}))).bind
        (fun y => F.realStartKernel R (y,t)) := by
  let X := F.interior x
  let k (n : ℕ) := startingStage E x + n
  have hkn (n : ℕ) : n ≤ k n := Nat.le_add_left n _
  have hkstart (n : ℕ) : startingStage E x ≤ k n := Nat.le_add_right _ _
  have hkm : Monotone k := fun _ _ h => Nat.add_le_add_left h _
  let rt := fun ω => r ω + t
  have hrt : Measurable rt := hr.add measurable_const
  let D (n : ℕ) := A ∩ {ω | rt ω < scalarInteriorHorizon (k n)}
  let V (q : Ω → ℝ≥0) (n : ℕ) := D n ∩ {ω | q ω < X.clock (k n) ω}
  let W (q : Ω → ℝ≥0) := A ∩ {ω | (q ω : WithTop ℝ≥0) < X.lifetime ω}
  have hClock (n : ℕ) : Measurable (X.clock n) := by
    apply measurable_of_Iic
    intro u
    simpa only [preimage, mem_Iic, WithTop.coe_le_coe] using ℱ.le u _ (X.clock_isStoppingTime n u)
  have hVm (q : Ω → ℝ≥0) (hq : Measurable q) (n : ℕ) : MeasurableSet (V q n) :=
    (hA.inter (measurableSet_lt hrt measurable_const)).inter (measurableSet_lt hq (hClock (k n)))
  have hWm (q : Ω → ℝ≥0) (hq : Measurable q) : MeasurableSet (W q) :=
    hA.inter (measurableSet_lt (WithTop.continuous_coe.measurable.comp hq)
      X.lifetime_isStoppingTime.measurable')
  have hEvent (q : Ω → ℝ≥0) : ∀ᵐ ω ∂P,
      (ω ∈ W q ↔ ∃ n, ω ∈ V q n) ∧ Monotone (fun n => ω ∈ V q n) := by
    filter_upwards [X.consistency_event] with ω hω
    simp only [V, W, D, mem_inter_iff, mem_ofPred_eq]
    constructor
    · constructor
      · rintro ⟨ha,hw⟩
        obtain ⟨n,hn⟩ := (X.clock_lt_lifetime_coverage ω (q ω)).mp hw
        obtain ⟨m,hm⟩ := scalarInteriorHorizon_covers (rt ω)
        let j := max n m
        have hnk : n ≤ k j := (le_max_left n m).trans (hkn j)
        have hmk : m ≤ k j := (le_max_right n m).trans (hkn j)
        exact ⟨j,⟨ha,hm.trans_le (scalarInteriorHorizon_monotone hmk)⟩,
          hn.trans_le (hω n (k j) hnk).1⟩
      · rintro ⟨n,⟨ha,_⟩,hn⟩
        exact ⟨ha,(X.clock_lt_lifetime_coverage ω (q ω)).mpr ⟨k n,hn⟩⟩
    · rintro i j hij ⟨⟨ha,hcap⟩,hi⟩
      exact ⟨⟨ha,hcap.trans_le (scalarInteriorHorizon_monotone (hkm hij))⟩,
        hi.trans_le (hω (k i) (k j) (hkm hij)).1⟩
  have hLimit (y : ℝ) (U : Set ℝ) (hU : MeasurableSet U) :
      F.realStartKernel R (y,t) U = ⨆ n, F.stageExtendedKernel (k n) (y,t) U := by
    rw [F.realStartKernel_apply_eq_iSup_stageExtendedKernel R (y,t) hU]
    apply le_antisymm
    · exact iSup_le fun n => le_iSup_of_le n (F.stageExtendedKernel_monotone R (hkn n) (y,t) U)
    · exact iSup_le fun n => le_iSup (fun j => F.stageExtendedKernel j (y,t) U) (k n)
  have hXjm : Measurable (fun p : ℝ≥0 × Ω => X.path p.1 p.2) := X.path_joint_measurable
  have hXm (q : Ω → ℝ≥0) (hq : Measurable q) : Measurable (fun ω => X.path (q ω) ω) := by
    let p : Ω → ℝ≥0 × Ω := fun ω => (q ω,ω)
    have hp : Measurable p := hq.prodMk measurable_id
    change Measurable ((fun z : ℝ≥0 × Ω => X.path z.1 z.2) ∘ p)
    exact hXjm.comp hp
  refine map_restrict_eq_bind_of_killed_exhaustion P
    (fun ω => X.path (r ω) ω) (fun ω => X.path (rt ω) ω) (hXm r hr) (hXm rt hrt)
    (V r) (V rt) (W r) (W rt) (hVm r hr) (hVm rt hrt) (hWm r hr) (hWm rt hrt)
    (hEvent r) (hEvent rt) (fun n y => F.stageExtendedKernel (k n) (y,t))
    (fun y => F.realStartKernel R (y,t))
    (fun n => (F.stageExtendedKernel (k n)).measurable.comp (measurable_id.prodMk measurable_const))
    ((F.realStartKernel R).measurable.comp (measurable_id.prodMk measurable_const))
    (fun _ _ h y => F.stageExtendedKernel_monotone R (hkm h) (y,t)) hLimit ?_
  intro n
  let z : Ioo (E.lower (k n)) (E.upper (k n)) :=
    ⟨x.val,stage_inside (hkstart n) (mem_startingStage E x)⟩
  let S := (F.stages (k n)).stopped z
  have hp := F.stage_path_eq R x (k n) (hkstart n)
  have hReplace (q : Ω → ℝ≥0) (hq : Measurable q) :
      Measure.map (fun ω => S.path (q ω) ω) (P.restrict (D n ∩
        {ω | q ω < scalarInteriorExit S.path (E.lower (k n)) (E.upper (k n)) (scalarInteriorHorizon (k n)) ω})) =
        Measure.map (fun ω => X.path (q ω) ω) (P.restrict (V q n)) := by
    have hEvents : (D n ∩ {ω | q ω < scalarInteriorExit S.path (E.lower (k n)) (E.upper (k n))
        (scalarInteriorHorizon (k n)) ω}) =ᵐ[P] V q n := by
      filter_upwards [hp] with ω hω
      have he : scalarInteriorExit S.path (E.lower (k n)) (E.upper (k n))
          (scalarInteriorHorizon (k n)) ω = X.clock (k n) ω := hω.1
      simp only [V, mem_inter_iff, mem_ofPred_eq, he]
    rw [Measure.restrict_congr_set hEvents]
    apply Measure.map_congr
    apply (ae_restrict_iff' (hVm q hq n)).mpr
    filter_upwards [hp] with ω hω hωV
    exact hω.2 (q ω) hωV.2.le
  have h := hCompact (k n) z
  change Measure.map (fun ω => S.path (rt ω) ω) (P.restrict (D n ∩ {ω | rt ω < scalarInteriorExit
    S.path (E.lower (k n)) (E.upper (k n)) (scalarInteriorHorizon (k n)) ω})) =
    (Measure.map (fun ω => S.path (r ω) ω) (P.restrict (D n ∩ {ω | r ω < scalarInteriorExit
      S.path (E.lower (k n)) (E.upper (k n)) (scalarInteriorHorizon (k n)) ω}))).bind
      (fun y => F.stageExtendedKernel (k n) (y,t)) at h
  rwa [hReplace rt hrt, hReplace r hr] at h

/-- The conditional killed law at the actual interior lifetime, given
deterministic restart below the cap for each actual compact stage. -/
theorem restart_of_compact
    (hCompact : ∀ n (z : Ioo (E.lower n) (E.upper n)) (s t : ℝ≥0),
      s + t < scalarInteriorHorizon n → ∀ {A : Set Ω}, MeasurableSet[ℱ s] A →
      let S := (F.stages n).stopped z
      Measure.map (S.path (s + t)) (P.restrict (A ∩
        {ω | s + t < scalarInteriorExit S.path (E.lower n) (E.upper n) (scalarInteriorHorizon n) ω})) =
        (Measure.map (S.path s) (P.restrict (A ∩
          {ω | s < scalarInteriorExit S.path (E.lower n) (E.upper n) (scalarInteriorHorizon n) ω}))).bind
          (fun y => extendStartKernel measurableSet_Ioo (F.stages n).kernel (y,t)))
    (x : I) (s t : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    let X := F.interior x
    Measure.map (X.path (s + t)) (P.restrict (A ∩ {ω | ((s + t : ℝ≥0) : WithTop ℝ≥0) < X.lifetime ω})) =
      (Measure.map (X.path s) (P.restrict (A ∩ {ω | (s : WithTop ℝ≥0) < X.lifetime ω}))).bind
        (fun y => F.realStartKernel R (y,t)) := by
  refine F.restart_of_compact_at_measurable_time R x (fun _ => s) measurable_const t
    (ℱ.le s _ hA) ?_
  intro n z
  by_cases hcap : s + t < scalarInteriorHorizon n
  · simpa only [hcap, ofPred_true, inter_univ] using hCompact n z s t hcap hA
  · simp [hcap]

/-- The actual lifetime restarts at a finite stopping time, given the compact
restart at that time on events where the terminal observation is below the cap. -/
theorem restart_of_compact_at_finite_stoppingTime
    (x : I) {r : Ω → ℝ≥0} (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0))) (t : ℝ≥0)
    (hCompact : ∀ n (z : Ioo (E.lower n) (E.upper n)) {D : Set Ω},
      MeasurableSet[hr.measurableSpace] D → (∀ ω ∈ D, r ω + t < scalarInteriorHorizon n) →
      let S := (F.stages n).stopped z
      Measure.map (fun ω => S.path (r ω + t) ω) (P.restrict (D ∩
        {ω | r ω + t < scalarInteriorExit S.path (E.lower n) (E.upper n) (scalarInteriorHorizon n) ω})) =
        (Measure.map (fun ω => S.path (r ω) ω) (P.restrict (D ∩
          {ω | r ω < scalarInteriorExit S.path (E.lower n) (E.upper n) (scalarInteriorHorizon n) ω}))).bind
          (fun y => extendStartKernel measurableSet_Ioo (F.stages n).kernel (y,t)))
    {A : Set Ω} (hA : MeasurableSet[hr.measurableSpace] A) :
    let X := F.interior x
    Measure.map (fun ω => X.path (r ω + t) ω) (P.restrict (A ∩
      {ω | ((r ω + t : ℝ≥0) : WithTop ℝ≥0) < X.lifetime ω})) =
      (Measure.map (fun ω => X.path (r ω) ω) (P.restrict (A ∩
        {ω | (r ω : WithTop ℝ≥0) < X.lifetime ω}))).bind
        (fun y => F.realStartKernel R (y,t)) := by
  have hrm : Measurable[hr.measurableSpace] r := by
    let : MeasurableSpace Ω := hr.measurableSpace
    apply measurable_of_Iic
    intro u
    simpa only [preimage, mem_Iic, WithTop.coe_le_coe] using hr.measurableSet_le' u
  refine F.restart_of_compact_at_measurable_time R x r (hrm.mono hr.measurableSpace_le le_rfl) t
    (hr.measurableSpace_le _ hA) ?_
  intro n z
  let : MeasurableSpace Ω := hr.measurableSpace
  exact hCompact n z (hA.inter (measurableSet_lt (hrm.add measurable_const) measurable_const))
    (fun _ hω => hω.2)

end InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily
