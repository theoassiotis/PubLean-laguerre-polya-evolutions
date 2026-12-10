module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftOneWallLifetimeKernel
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeLimit

/-! Strong Markov restart through the actual maximal lifetime of a mixed
reflecting/killable scalar source diffusion. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall : ℝ}
  {E : ScalarOneWallExhaustion I isLower wall}

variable (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I)
  {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
  (hnoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)

include hNull R D hb hρ hnoise in
private theorem oneWallLifetimeChart_restart
    (C : OneWallLifetimeCharts a b E hB ℱ hBa hind)
    (n : ℕ) (x : ℝ) {r : Ω → ℝ≥0}
    (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0))) (t : ℝ≥0)
    {A : Set Ω} (hA : MeasurableSet[hr.measurableSpace] A) :
    let X := oneWallLifetimeChartPath C n x
    let κ := oneWallLifetimeChartClock C n x
    let G := A ∩ {ω | r ω+t < scalarInteriorHorizon n}
    Measure.map (fun ω => X (r ω+t) ω) (P.restrict (G ∩ {ω | r ω+t < κ ω})) =
      (Measure.map (fun ω => X (r ω) ω) (P.restrict (G ∩ {ω | r ω < κ ω}))).bind
        (fun y => oneWallLifetimeChartLaw C n (y,t)) := by
  by_cases hx : x ∈ Icc (E.lower n) (E.upper n)
  · let l := E.lower n
    let u := E.upper n
    let S := C n ⟨x,hx⟩
    let X := fun s ω => S.path ω s
    let H := scalarInteriorHorizon n
    let κ := compactScalarOneWallExit isLower l u X H
    let τ := compactScalarOneWallLifetime isLower l u X
    let G := A ∩ {ω | r ω+t < H}
    let ds := G ∩ {ω | r ω < κ ω}
    let hlu := E.lower_lt_upper n
    have hD : ScalarRegularEndpointLimits a b I (if isLower then l else u) :=
      (E.physical_wall n).symm ▸ D
    have hdom : Icc l u \ {if isLower then l else u} ⊆ I :=
      (E.physical_wall n).symm ▸ E.chart_subset n
    have hrStop := hr.measurable
    have hr₀ : Measurable[hr.measurableSpace] r := by
      apply measurable_of_Iic
      intro q
      simpa only [preimage,mem_Iic,WithTop.coe_le_coe] using
        (hrStop measurableSet_Iic : MeasurableSet[hr.measurableSpace]
          ((fun ω => (r ω : WithTop ℝ≥0)) ⁻¹' Iic (q : WithTop ℝ≥0)))
    have hG : MeasurableSet[hr.measurableSpace] G :=
      hA.inter (measurableSet_lt (hr₀.add measurable_const) measurable_const)
    have hLaw := compactScalarOneWall_stoppedFuture_eq_bind_of_bcPlus hNull R hlu hD hdom
      L hb hρ hnoise (C n) (⟨x,hx⟩ : Icc l u) hr t hG
    have hSets (q : Ω → ℝ≥0) (hq : ∀ ω, q ω ≤ r ω+t) :
        G ∩ {ω | (q ω : WithTop ℝ≥0) < τ ω} = G ∩ {ω | q ω < κ ω} := by
      ext ω
      change (ω ∈ G ∧ (q ω : WithTop ℝ≥0) < τ ω) ↔ (ω ∈ G ∧ q ω < κ ω)
      apply and_congr_right
      intro hω
      exact (compactScalarOneWallExit_lt_iff_lifetime isLower l u X H _ ω
        ((hq ω).trans_lt hω.2)).symm
    change Measure.map (fun ω => X (r ω+t) ω) (P.restrict (G ∩ {ω |
        ((r ω+t : ℝ≥0) : WithTop ℝ≥0) < τ ω})) =
      (Measure.map (fun ω => projIcc l u hlu.le (X (r ω) ω))
        (P.restrict (G ∩ {ω | (r ω : WithTop ℝ≥0) < τ ω}))).bind
        (fun y => compactScalarOneWallKernel (C n) y t) at hLaw
    rw [hSets (fun ω => r ω+t) (fun _ => le_rfl),hSets r (fun _ => le_self_add)] at hLaw
    simp only [oneWallLifetimeChartPath,oneWallLifetimeChartClock,dite_eq_left hx,scalarOneWallClock]
    change Measure.map (fun ω => X (r ω+t) ω) (P.restrict (G ∩ {ω | r ω+t < κ ω})) =
      (Measure.map (fun ω => X (r ω) ω) (P.restrict ds)).bind
        (fun y => oneWallLifetimeChartLaw C n (y,t))
    refine hLaw.trans ?_
    let η (ω : Ω) := X (r ω) ω
    have hη : Measurable η := measurable_scalar_observation X
      (fun q => ((S.adapted q).mono (ℱ.le q)).measurable)
      (fun ω => (S.path ω).continuous) r (stopping_time_nnreal_measurable hr)
    have hK := measurable_compactScalarOneWallKernel_of_bcPlus hNull R hlu hD hdom
      L hb hρ hnoise (C n)
    have hKt : Measurable (fun y => compactScalarOneWallKernel (C n) y t) :=
      hK.comp (measurable_id.prodMk measurable_const)
    have hc := measurable_oneWallLifetimeChartLaw C hNull R D L hb hρ hnoise n
    have hct : Measurable (fun y => oneWallLifetimeChartLaw C n (y,t)) :=
      hc.comp (measurable_id.prodMk measurable_const)
    have hProj : Measurable (projIcc l u hlu.le) := continuous_projIcc.measurable
    change (Measure.map (projIcc l u hlu.le ∘ η) (P.restrict ds)).bind
      (fun y => compactScalarOneWallKernel (C n) y t) =
      (Measure.map η (P.restrict ds)).bind (fun y => oneWallLifetimeChartLaw C n (y,t))
    rw [← Measure.map_map hProj hη,
      Measure.bind_map hProj.aemeasurable hKt.aemeasurable]
    have hKpt : Measurable (fun y => compactScalarOneWallKernel (C n) (projIcc l u hlu.le y) t) :=
      hKt.comp hProj
    rw [Measure.bind_map hη.aemeasurable hKpt.aemeasurable,
      Measure.bind_map hη.aemeasurable hct.aemeasurable]
    apply Measure.bind_congr_right
    have hκ : Measurable κ := stopping_time_nnreal_measurable
      (compactScalarOneWallExit_isStoppingTime S.adapted
        (fun ω => (S.path ω).continuous) isLower l u H)
    have hds : MeasurableSet ds := (hr.measurableSpace_le G hG).inter
      (measurableSet_lt (stopping_time_nnreal_measurable hr) hκ)
    filter_upwards [ae_restrict_of_ae S.wall_bound,ae_restrict_mem hds] with ω hw hω
    have hmem : η ω ∈ Icc l u := compactScalarOneWallExit_prefix_mem isLower l u
      (S.path ω).continuous (by rw [show X 0 ω = x from S.initial ω]; exact hx) hw hω.2.le
    have ht : t < H := (le_add_self : t ≤ r ω+t).trans_lt hω.1.2
    rw [oneWallLifetimeChartLaw_eq_of_mem C n (η ω,t) hmem ht]
    change compactScalarOneWallKernel (C n) (projIcc l u hlu.le (η ω)) t = _
    have hAt : projIcc l u hlu.le (η ω) = (⟨η ω,hmem⟩ : Icc l u) :=
      projIcc_of_mem hlu.le hmem
    exact congrArg (fun y : Icc l u => compactScalarOneWallKernel (C n) y t) hAt
  · have he (q : Ω → ℝ≥0) : {ω | q ω < oneWallLifetimeChartClock C n x ω} = ∅ := by
      ext ω
      simp only [oneWallLifetimeChartClock,dite_eq_right hx,mem_ofPred_eq,not_lt_zero,mem_empty_iff_false]
    simp only [he,inter_empty,Measure.restrict_empty,Measure.map_zero,Measure.bind_zero_left]

namespace OneWallLifetimeKernelFamily

variable (F : OneWallLifetimeKernelFamily a b E hB ℱ hBa hind)

include hNull R D hb hρ hnoise in
/-- The exact conditional killed law at an arbitrary finite stopping
time for the maximal mixed-endpoint source solution. -/
theorem restart_of_finite_stoppingTime
    (x : ↑(insert wall I : Set ℝ)) {r : Ω → ℝ≥0}
    (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0))) (t : ℝ≥0)
    {A : Set Ω} (hA : MeasurableSet[hr.measurableSpace] A) :
    let X := F.actual x
    Measure.map (fun ω => X.path (r ω+t) ω)
        (P.restrict (A ∩ {ω | ((r ω+t : ℝ≥0) : WithTop ℝ≥0) < X.lifetime ω})) =
      (Measure.map (fun ω => X.path (r ω) ω)
        (P.restrict (A ∩ {ω | (r ω : WithTop ℝ≥0) < X.lifetime ω}))).bind
        (fun y => F.realStartKernel hNull R D L hb hρ hnoise (y,t)) := by
  let X := F.actual x
  let κ (n : ℕ) := oneWallLifetimeChartClock F.charts n x.1
  let Z (n : ℕ) := oneWallLifetimeChartPath F.charts n x.1
  let rt (ω : Ω) := r ω+t
  let G (n : ℕ) := A ∩ {ω | rt ω < scalarInteriorHorizon n}
  let V (q : Ω → ℝ≥0) (n : ℕ) := G n ∩ {ω | q ω < κ n ω}
  let W (q : Ω → ℝ≥0) := A ∩ {ω | (q ω : WithTop ℝ≥0) < X.lifetime ω}
  have hrm := stopping_time_nnreal_measurable hr
  have hrt : Measurable rt := hrm.add measurable_const
  have hClock (n : ℕ) : Measurable (κ n) := stopping_time_nnreal_measurable
    (oneWallLifetimeChartClock_isStoppingTime F.charts n x.1)
  have hVm (q : Ω → ℝ≥0) (hq : Measurable q) (n : ℕ) : MeasurableSet (V q n) :=
    ((hr.measurableSpace_le A hA).inter (measurableSet_lt hrt measurable_const)).inter
      (measurableSet_lt hq (hClock n))
  have hWm (q : Ω → ℝ≥0) (hq : Measurable q) : MeasurableSet (W q) :=
    (hr.measurableSpace_le A hA).inter (measurableSet_lt
      (WithTop.measurable_coe.comp hq) X.lifetime_isStoppingTime.measurable')
  have hRec := oneWallLifetimeChart_recovers_source F.charts R D L hb hρ hnoise X
  have hCon : ∀ᵐ ω ∂P, ∀ n m : ℕ, n ≤ m → κ n ω ≤ κ m ω := by
    apply ae_all_iff.mpr
    intro n
    apply ae_all_iff.mpr
    intro m
    by_cases hnm : n ≤ m
    · exact (oneWallLifetimeChart_consistent F.charts R D L hb hρ hnoise x.1 hnm).mono
        fun _ h _ => h.1
    · exact Eventually.of_forall fun _ h => (hnm h).elim
  have hEvent (q : Ω → ℝ≥0) : ∀ᵐ ω ∂P,
      (ω ∈ W q ↔ ∃ n, ω ∈ V q n) ∧ Monotone (fun n => ω ∈ V q n) := by
    filter_upwards [hRec,hCon] with ω he hc
    simp only [W,V,G,mem_inter_iff,mem_ofPred_eq]
    have hAlive : (q ω : WithTop ℝ≥0) < X.lifetime ω ↔ ∃ n, q ω < κ n ω := by
      rw [← he.1,lt_iSup_iff]
      simp only [WithTop.coe_lt_coe]
      rfl
    constructor
    · constructor
      · rintro ⟨hA,hq⟩
        obtain ⟨n,hn⟩ := hAlive.mp hq
        obtain ⟨m,hm⟩ := scalarInteriorHorizon_covers (rt ω)
        exact ⟨max n m,⟨hA,hm.trans_le (scalarInteriorHorizon_monotone (le_max_right n m))⟩,
          hn.trans_le (hc n (max n m) (le_max_left n m))⟩
      · rintro ⟨n,⟨hA,_⟩,hn⟩
        exact ⟨hA,hAlive.mpr ⟨n,hn⟩⟩
    · rintro n m hnm ⟨⟨hA,ht⟩,hn⟩
      exact ⟨⟨hA,ht.trans_le (scalarInteriorHorizon_monotone hnm)⟩,hn.trans_le (hc n m hnm)⟩
  have hObs (q : Ω → ℝ≥0) (hq : Measurable q) : Measurable (fun ω => X.path (q ω) ω) :=
    X.measurable_path_observation q hq
  let K := F.realStartKernel hNull R D L hb hρ hnoise
  let Kc (n : ℕ) (y : ℝ) := oneWallLifetimeChartLaw F.charts n (y,t)
  let Kl (y : ℝ) := K (y,t)
  have hKm (n : ℕ) : Measurable (Kc n) :=
    (measurable_oneWallLifetimeChartLaw F.charts hNull R D L hb hρ hnoise n).comp
      (measurable_id.prodMk measurable_const)
  have hKlm : Measurable Kl := K.measurable.comp (measurable_id.prodMk measurable_const)
  have hKCon : Monotone Kc := fun _ _ h y =>
    oneWallLifetimeChartLaw_monotone F.charts R D L hb hρ hnoise h (y,t)
  have hKlim (y : ℝ) (S : Set ℝ) (hS : MeasurableSet S) :
      Kl y S = ⨆ n, Kc n y S :=
    F.realStartKernel_apply_eq_iSup_chart hNull R D L hb hρ hnoise (y,t) hS
  have hPiece (n : ℕ) :
      Measure.map (fun ω => X.path (rt ω) ω) (P.restrict (V rt n)) =
        (Measure.map (fun ω => X.path (r ω) ω) (P.restrict (V r n))).bind (Kc n) := by
    have hStage := oneWallLifetimeChart_restart hNull R D L hb hρ hnoise F.charts n x.1 hr t hA
    have he (q : Ω → ℝ≥0) (hq : Measurable q) :
        (fun ω => Z n (q ω) ω) =ᵐ[P.restrict (V q n)] (fun ω => X.path (q ω) ω) :=
      (ae_restrict_iff' (hVm q hq n)).mpr (by
        filter_upwards [hRec] with ω h hω
        exact h.2 n (q ω) hω.2.le)
    change Measure.map (fun ω => Z n (rt ω) ω) (P.restrict (V rt n)) =
      (Measure.map (fun ω => Z n (r ω) ω) (P.restrict (V r n))).bind (Kc n) at hStage
    rw [Measure.map_congr (he r hrm),Measure.map_congr (he rt hrt)] at hStage
    exact hStage
  change Measure.map (fun ω => X.path (rt ω) ω) (P.restrict (W rt)) =
    (Measure.map (fun ω => X.path (r ω) ω) (P.restrict (W r))).bind Kl
  exact map_restrict_eq_bind_of_killed_exhaustion P
    (fun ω => X.path (r ω) ω) (fun ω => X.path (rt ω) ω) (hObs r hrm) (hObs rt hrt)
    (V r) (V rt) (W r) (W rt) (hVm r hrm) (hVm rt hrt) (hWm r hrm) (hWm rt hrt)
    (hEvent r) (hEvent rt) Kc Kl hKm hKlm hKCon hKlim hPiece

end OneWallLifetimeKernelFamily

end InterlacingDiffusions.Stochastic.ScalarStartLaw
