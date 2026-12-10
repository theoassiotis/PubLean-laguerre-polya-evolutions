module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftOneWallLifetimeApprox

/-! The jointly measurable subprobability kernel of the actual mixed
reflecting/killable scalar lifetime. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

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

variable (C : OneWallLifetimeCharts a b E hB ℱ hBa hind)

/-- Literal chart law: strict survival before the first artificial hit
and deterministic stage cap, extended to zero at starts outside the chart. -/
def oneWallLifetimeChartLaw (n : ℕ) (q : ℝ × ℝ≥0) : Measure ℝ :=
  Measure.map (oneWallLifetimeChartPath C n q.1 q.2)
    (P.restrict {ω | q.2 < oneWallLifetimeChartClock C n q.1 ω})

theorem oneWallLifetimeChartLaw_eq_of_mem (n : ℕ) (q : ℝ × ℝ≥0)
    (hq : q.1 ∈ Icc (E.lower n) (E.upper n)) (ht : q.2 < scalarInteriorHorizon n) :
    oneWallLifetimeChartLaw C n q = compactScalarOneWallKernel (C n) ⟨q.1,hq⟩ q.2 := by
  let X := fun s ω => (C n ⟨q.1,hq⟩).path ω s
  have hP : oneWallLifetimeChartPath C n q.1 q.2 = X q.2 := by
    funext ω
    simp only [oneWallLifetimeChartPath,dite_eq_left hq,X]
  have hE : {ω | q.2 < oneWallLifetimeChartClock C n q.1 ω} =
      {ω | (q.2 : WithTop ℝ≥0) < compactScalarOneWallLifetime isLower (E.lower n) (E.upper n) X ω} := by
    ext ω
    simp only [oneWallLifetimeChartClock,dite_eq_left hq,scalarOneWallClock,mem_ofPred_eq]
    exact compactScalarOneWallExit_lt_iff_lifetime isLower (E.lower n) (E.upper n)
      X (scalarInteriorHorizon n) q.2 ω ht
  rw [oneWallLifetimeChartLaw,hP,hE]
  rfl

private theorem oneWallLifetimeChartLaw_eq_zero_of_notMem (n : ℕ)
    (q : ℝ × ℝ≥0) (hq : q.1 ∉ Icc (E.lower n) (E.upper n)) :
    oneWallLifetimeChartLaw C n q = 0 := by
  have he : {ω | q.2 < oneWallLifetimeChartClock C n q.1 ω} = ∅ := by
    ext ω
    simp only [oneWallLifetimeChartClock,dite_eq_right hq,mem_ofPred_eq,not_lt_zero,mem_empty_iff_false]
  simp only [oneWallLifetimeChartLaw,he,Measure.restrict_empty,Measure.map_zero]

private theorem oneWallLifetimeChartLaw_eq_zero_of_horizon (n : ℕ)
    (q : ℝ × ℝ≥0) (ht : scalarInteriorHorizon n ≤ q.2) :
    oneWallLifetimeChartLaw C n q = 0 := by
  have he : {ω | q.2 < oneWallLifetimeChartClock C n q.1 ω} = ∅ := by
    ext ω
    exact iff_false_intro (not_lt_of_ge ((oneWallLifetimeChartClock_le_horizon C n q.1 ω).trans ht))
  simp only [oneWallLifetimeChartLaw,he,Measure.restrict_empty,Measure.map_zero]

variable (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I)
  {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
  (hnoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)

include hNull R D hb hρ hnoise in
theorem measurable_oneWallLifetimeChartLaw (n : ℕ) : Measurable (oneWallLifetimeChartLaw C n) := by
  let K : Kernel (Icc (E.lower n) (E.upper n) × ℝ≥0) ℝ :=
    ⟨fun q => compactScalarOneWallKernel (C n) q.1 q.2,
      measurable_compactScalarOneWallKernel_of_bcPlus hNull R (E.lower_lt_upper n)
        ((E.physical_wall n).symm ▸ D) ((E.physical_wall n).symm ▸ E.chart_subset n)
        L hb hρ hnoise (C n)⟩
  let U : Set (ℝ × ℝ≥0) := {q | q.2 < scalarInteriorHorizon n}
  have hU : MeasurableSet U := measurableSet_lt measurable_snd measurable_const
  have he : oneWallLifetimeChartLaw C n =
      U.piecewise (extendStartKernel measurableSet_Icc K) (fun _ => 0) := by
    funext q
    by_cases ht : q.2 < scalarInteriorHorizon n
    · rw [piecewise_eq_of_mem _ _ _ (show q ∈ U from ht)]
      by_cases hq : q.1 ∈ Icc (E.lower n) (E.upper n)
      · rw [extendStartKernel_apply_of_mem measurableSet_Icc K _ hq]
        exact oneWallLifetimeChartLaw_eq_of_mem C n q hq ht
      · rw [extendStartKernel_apply_of_notMem measurableSet_Icc K _ hq]
        exact oneWallLifetimeChartLaw_eq_zero_of_notMem C n q hq
    · rw [piecewise_eq_of_notMem _ _ _ (show q ∉ U from ht)]
      exact oneWallLifetimeChartLaw_eq_zero_of_horizon C n q (le_of_not_gt ht)
  rw [he]
  exact (extendStartKernel measurableSet_Icc K).measurable.piecewise hU measurable_const

theorem oneWallLifetimeChartLaw_apply (n : ℕ) (q : ℝ × ℝ≥0) {S : Set ℝ} (hS : MeasurableSet S) :
    oneWallLifetimeChartLaw C n q S =
      P {ω | oneWallLifetimeChartPath C n q.1 q.2 ω ∈ S ∧ q.2 < oneWallLifetimeChartClock C n q.1 ω} := by
  have hX : Measurable (oneWallLifetimeChartPath C n q.1 q.2) :=
    (((oneWallLifetimeChartPath_adapted C n q.1) q.2).mono (ℱ.le q.2)).measurable
  rw [oneWallLifetimeChartLaw,Measure.map_apply hX hS,Measure.restrict_apply (hX hS)]
  rfl

include R D hb hρ hnoise in
theorem oneWallLifetimeChartLaw_monotone : Monotone (oneWallLifetimeChartLaw C) := by
  intro n m hnm q
  apply Measure.le_iff.mpr
  intro S hS
  rw [oneWallLifetimeChartLaw_apply C n q hS,oneWallLifetimeChartLaw_apply C m q hS]
  apply measure_mono_ae
  filter_upwards [oneWallLifetimeChart_consistent C R D L hb hρ hnoise q.1 hnm] with ω he hω
  exact ⟨(he.2 q.2 hω.2.le) ▸ hω.1,hω.2.trans_le he.1⟩

/-- Alongside the common compact family, retain the literal maximal solution
at each start in the original half-closed interval. Different starts may
use different containing exhaustions in the source construction. -/
structure OneWallLifetimeKernelFamily (a b : ℝ → ℝ) (E : ScalarOneWallExhaustion I isLower wall)
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P) where
  charts : OneWallLifetimeCharts a b E hB ℱ hBa hind
  startingExhaustion : ↑(insert wall I : Set ℝ) → ScalarOneWallExhaustion I isLower wall
  actual : ∀ x : ↑(insert wall I : Set ℝ), ScalarOneWallFamily P B hB ℱ hBa hind
    (fun z => Real.sqrt (2*a z)) b (startingExhaustion x) (fun _ => x.1)

include hNull R D hb hρ hnoise in
/-- Actual source solutions for the entire one-wall state space. -/
theorem exists_oneWallLifetimeKernelFamily_of_bcPlus
    (hWall : wall ∈ closure I)
    (hSide : ∀ y ∈ I, if isLower then wall < y else y < wall) :
    Nonempty (OneWallLifetimeKernelFamily a b E hB ℱ hBa hind) := by
  obtain ⟨C⟩ := exists_oneWallLifetimeCharts_of_bcPlus (E := E)
    (hB := hB) (hBa := hBa) (hind := hind) hNull R D L hb hρ hnoise
  have hs (x : ↑(insert wall I : Set ℝ)) := exists_scalarOneWallLifetime_of_bcPlus hB ℱ hBa hind
    (fun N _ hN => hNull N hN) R isLower D hWall hSide L hb hρ hnoise x.property
  exact ⟨⟨C,fun x => (hs x).choose,fun x => (hs x).choose_spec.some⟩⟩

namespace OneWallLifetimeKernelFamily

variable (F : OneWallLifetimeKernelFamily a b E hB ℱ hBa hind)

/-- Literal maximal lifetime killing on the actual original-coefficient
solution at the specified start. -/
def law (x : ↑(insert wall I : Set ℝ)) (t : ℝ≥0) : Measure ℝ :=
  Measure.map ((F.actual x).path t) (P.restrict {ω | (t : WithTop ℝ≥0) < (F.actual x).lifetime ω})

theorem law_apply (x : ↑(insert wall I : Set ℝ)) (t : ℝ≥0) {S : Set ℝ} (hS : MeasurableSet S) :
    F.law x t S = P {ω | (F.actual x).path t ω ∈ S ∧ (t : WithTop ℝ≥0) < (F.actual x).lifetime ω} := by
  have hX : Measurable ((F.actual x).path t) :=
    (((F.actual x).path_adapted t).mono (ℱ.le t)).measurable
  rw [law,Measure.map_apply hX hS,Measure.restrict_apply (hX hS)]
  rfl

include R D hb hρ hnoise in
theorem law_apply_eq_iSup_chart (x : ↑(insert wall I : Set ℝ)) (t : ℝ≥0) {S : Set ℝ} (hS : MeasurableSet S) :
    F.law x t S = ⨆ n, oneWallLifetimeChartLaw F.charts n (x.1,t) S := by
  let X := F.actual x
  let κ (n : ℕ) := oneWallLifetimeChartClock F.charts n x.1
  let Z (n : ℕ) := oneWallLifetimeChartPath F.charts n x.1
  let A (n : ℕ) := {ω | Z n t ω ∈ S ∧ t < κ n ω}
  let A' (n : ℕ) := {ω | X.path t ω ∈ S ∧ t < κ n ω}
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
  have he (n : ℕ) : A n =ᵐ[P] A' n := by
    filter_upwards [hRec] with ω heω
    change (Z n t ω ∈ S ∧ t < κ n ω) = (X.path t ω ∈ S ∧ t < κ n ω)
    exact propext (and_congr_left fun ht => by
      change oneWallLifetimeChartPath F.charts n x.1 t ω ∈ S ↔ _
      rw [heω.2 n t ht.le])
  have hUnion : (⋃ n, A' n) =ᵐ[P] {ω | X.path t ω ∈ S ∧ (t : WithTop ℝ≥0) < X.lifetime ω} := by
    filter_upwards [hRec] with ω h
    simp only [A',mem_iUnion,mem_ofPred_eq]
    rw [← h.1,lt_iSup_iff]
    exact propext (by simp only [WithTop.coe_lt_coe,exists_and_left]; rfl)
  rw [F.law_apply x t hS]
  change P {ω | X.path t ω ∈ S ∧ (t : WithTop ℝ≥0) < X.lifetime ω} = _
  rw [← measure_congr hUnion,measure_iUnion_eq_iSup_accumulate]
  have hEval (n : ℕ) : oneWallLifetimeChartLaw F.charts n (x.1,t) S = P (A' n) :=
    (oneWallLifetimeChartLaw_apply F.charts n (x.1,t) hS).trans (measure_congr (he n))
  apply iSup_congr
  intro n
  rw [hEval]
  apply measure_congr
  filter_upwards [hCon] with ω he
  simp only [mem_accumulate,A',mem_ofPred_eq]
  apply propext
  constructor
  · rintro ⟨m,hm,hs,ht⟩
    exact ⟨hs,ht.trans_le (he m n hm)⟩
  · rintro ⟨hs,ht⟩
    exact ⟨n,le_rfl,hs,ht⟩

include hNull R D hb hρ hnoise in
theorem measurable_law : Measurable (fun q : ↑(insert wall I : Set ℝ) × ℝ≥0 => F.law q.1 q.2) := by
  apply Measure.measurable_of_measurable_coe
  intro S hS
  simp_rw [F.law_apply_eq_iSup_chart R D L hb hρ hnoise _ _ hS]
  exact Measurable.iSup fun n => (Measure.measurable_coe hS).comp
    ((measurable_oneWallLifetimeChartLaw F.charts hNull R D L hb hρ hnoise n).comp
      ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd))

/-- The actual source half-closed lifetime kernel. -/
def kernel : Kernel (↑(insert wall I : Set ℝ) × ℝ≥0) ℝ :=
  ⟨fun q => F.law q.1 q.2,F.measurable_law hNull R D L hb hρ hnoise⟩

/-- Use the real observation of the stopping position directly, with zero
measure outside the source state space. -/
def realStartKernel : Kernel (ℝ × ℝ≥0) ℝ :=
  extendStartKernel (R.isOpen.measurableSet.insert wall) (F.kernel hNull R D L hb hρ hnoise)

theorem kernel_mass_le_one (q : ↑(insert wall I : Set ℝ) × ℝ≥0) :
    F.kernel hNull R D L hb hρ hnoise q univ ≤ 1 := by
  change F.law q.1 q.2 univ ≤ 1
  rw [F.law_apply q.1 q.2 MeasurableSet.univ]
  exact (measure_mono (subset_univ _)).trans_eq (measure_univ : P univ = 1)

theorem realStartKernel_mass_le_one (q : ℝ × ℝ≥0) :
    F.realStartKernel hNull R D L hb hρ hnoise q univ ≤ 1 :=
  extendStartKernel_mass_le_one (R.isOpen.measurableSet.insert wall) _
    (F.kernel_mass_le_one hNull R D L hb hρ hnoise) q

theorem realStartKernel_apply_of_mem (q : ℝ × ℝ≥0) (hq : q.1 ∈ insert wall I) :
    F.realStartKernel hNull R D L hb hρ hnoise q = F.law ⟨q.1,hq⟩ q.2 :=
  extendStartKernel_apply_of_mem (R.isOpen.measurableSet.insert wall) _ q hq

theorem realStartKernel_apply_of_notMem (q : ℝ × ℝ≥0) (hq : q.1 ∉ insert wall I) :
    F.realStartKernel hNull R D L hb hρ hnoise q = 0 :=
  extendStartKernel_apply_of_notMem (R.isOpen.measurableSet.insert wall) _ q hq

/-- Every source lifetime law at time zero is the actual initial point. -/
theorem law_zero (x : ↑(insert wall I : Set ℝ)) : F.law x 0 = Measure.dirac x.1 := by
  have he : {ω | (↑(0 : ℝ≥0) : WithTop ℝ≥0) < (F.actual x).lifetime ω} = univ := by
    ext ω
    simp only [WithTop.coe_zero,mem_ofPred_eq,mem_univ,iff_true]
    exact (F.actual x).lifetime_pos ω
  rw [law,he,Measure.restrict_univ]
  have hp : (F.actual x).path 0 = fun _ => x.1 :=
    funext fun ω => (F.actual x).path_initial ω
  rw [hp,Measure.map_const,measure_univ,one_smul]

include R in
/-- A surviving transition takes values only in the original interior
or at the physical reflecting wall. -/
theorem law_compl_eq_zero (x : ↑(insert wall I : Set ℝ)) (t : ℝ≥0) :
    F.law x t (insert wall I)ᶜ = 0 := by
  rw [F.law_apply x t (R.isOpen.measurableSet.insert wall).compl]
  apply ae_eq_empty.mp
  filter_upwards [(F.actual x).path_mem_before_lifetime] with ω h
  simp only [mem_compl_iff,mem_ofPred_eq,mem_empty_iff_false]
  exact eq_false (fun he => he.1 (h t he.2))

theorem realStartKernel_apply_eq_iSup_chart (q : ℝ × ℝ≥0) {S : Set ℝ} (hS : MeasurableSet S) :
    F.realStartKernel hNull R D L hb hρ hnoise q S =
      ⨆ n, oneWallLifetimeChartLaw F.charts n q S := by
  by_cases hq : q.1 ∈ insert wall I
  · rw [realStartKernel,extendStartKernel_apply_of_mem _ _ q hq]
    exact F.law_apply_eq_iSup_chart R D L hb hρ hnoise ⟨q.1,hq⟩ q.2 hS
  · rw [realStartKernel,extendStartKernel_apply_of_notMem _ _ q hq]
    have hstage (n : ℕ) : oneWallLifetimeChartLaw F.charts n q = 0 :=
      oneWallLifetimeChartLaw_eq_zero_of_notMem F.charts n q (fun h => hq (E.chart_subset_state n h))
    simp [hstage]

end OneWallLifetimeKernelFamily

end InterlacingDiffusions.Stochastic.ScalarStartLaw
