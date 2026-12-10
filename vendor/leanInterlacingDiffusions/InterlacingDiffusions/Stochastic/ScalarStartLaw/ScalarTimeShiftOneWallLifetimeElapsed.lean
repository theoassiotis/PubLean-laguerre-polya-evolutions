module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftOneWallElapsedTests
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftOneWallLifetimeRight
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftOneWallLifetimeRestart
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! The exact one-wall killed conditional law at a stopped-measurable
elapsed time. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory BoundedContinuousFunction
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianReal B P} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {isLower : Bool} {wall : ℝ}
  {E : ScalarOneWallExhaustion I isLower wall}
  (F : OneWallLifetimeKernelFamily a b E hB ℱ hBa hind)
  (hNull : ∀ N : Set Ω, P N=0 → MeasurableSet[ℱ 0] N)
  (R : ScalarDiffusionRegularOn a b I) (D : ScalarRegularEndpointLimits a b I wall)
  (L : ℝ≥0) (hb : LipschitzOnWith L b I)
  {ρ : ℝ → ℝ} (hρ : Analysis.YWModulusData ρ)
  (hnoise : ∀ x ∈ I, ∀ y ∈ I, x ≠ y →
    (Real.sqrt (a x) - Real.sqrt (a y))^2 ≤ ρ |x-y|)

include hNull R D hb hρ hnoise in
/-- Test the actual killed one-wall future at any stopped-measurable elapsed
time. Upper time approximation keeps the original strict killing event. -/
theorem integral_restart_of_finite_stoppingTime_elapsed
    (x : ↑(insert wall I : Set ℝ)) {r : Ω → ℝ≥0}
    (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)))
    (q : Ω → ℝ≥0) (hq : Measurable[hr.measurableSpace] q)
    {A : Set Ω} (hA : MeasurableSet[hr.measurableSpace] A) (g : ℝ →ᵇ ℝ) :
    let X := F.actual x
    (∫ ω in A ∩ {ω | ((r ω+q ω : ℝ≥0) : WithTop ℝ≥0) < X.lifetime ω},
      g (X.path (r ω+q ω) ω) ∂P) =
      ∫ ω in A ∩ {ω | (r ω : WithTop ℝ≥0) < X.lifetime ω},
        (∫ y, g y ∂F.realStartKernel hNull R D L hb hρ hnoise (X.path (r ω) ω,q ω)) ∂P := by
  let X := F.actual x
  let K := F.realStartKernel hNull R D L hb hρ hnoise
  let H (p : ℝ × ℝ≥0) := ∫ y, g y ∂K p
  let live (v : Ω → ℝ≥0) := {ω | (v ω : WithTop ℝ≥0) < X.lifetime ω}
  let Y (v : ℝ≥0) := (live (fun ω => r ω+v)).indicator (fun ω => g (X.path (r ω+v) ω))
  let Z (v : ℝ≥0) := (live r).indicator (fun ω => H (X.path (r ω) ω,v))
  have hrm : Measurable r := stopping_time_nnreal_measurable hr
  have hqm : Measurable q := hq.mono hr.measurableSpace_le le_rfl
  have hLive (v : Ω → ℝ≥0) (hv : Measurable v) : MeasurableSet (live v) :=
    measurableSet_lt (WithTop.measurable_coe.comp hv) X.lifetime_isStoppingTime.measurable'
  have hPath (v : Ω → ℝ≥0) (hv : Measurable v) : Measurable (fun ω => X.path (v ω) ω) :=
    X.measurable_path_observation v hv
  have hH : Measurable H := g.continuous.measurable.stronglyMeasurable.integral_kernel.measurable
  have hY : Measurable (fun p : ℝ≥0 × Ω => Y p.1 p.2) := by
    let rt (p : ℝ≥0 × Ω) := r p.2 + p.1
    have hrt : Measurable rt := (hrm.comp measurable_snd).add measurable_fst
    let J : Set (ℝ≥0 × Ω) := {p | (rt p : WithTop ℝ≥0) < X.lifetime p.2}
    have hJ : MeasurableSet J := measurableSet_lt (WithTop.measurable_coe.comp hrt)
      (X.lifetime_isStoppingTime.measurable'.comp measurable_snd)
    have he : (fun p : ℝ≥0 × Ω => Y p.1 p.2) =
        J.indicator (fun p => g (X.path (rt p) p.2)) := by
      funext p
      simp only [Y,J,live,rt,indicator_apply,mem_ofPred_eq]
    rw [he]
    exact (g.continuous.measurable.comp (X.path_joint_measurable.comp (hrt.prodMk measurable_snd))).indicator hJ
  have hZ : Measurable (fun p : ℝ≥0 × Ω => Z p.1 p.2) := by
    let J : Set (ℝ≥0 × Ω) := Prod.snd ⁻¹' live r
    have he : (fun p : ℝ≥0 × Ω => Z p.1 p.2) =
        J.indicator (fun p => H (X.path (r p.2) p.2,p.1)) := by
      funext p
      change (live r).indicator (fun ω => H (X.path (r ω) ω,p.1)) p.2 =
        J.indicator (fun p => H (X.path (r p.2) p.2,p.1)) p
      by_cases hp : p.2 ∈ live r
      · rw [indicator_of_mem hp,indicator_of_mem (show p ∈ J from hp)]
      · rw [indicator_of_notMem hp,indicator_of_notMem (show p ∉ J from hp)]
    rw [he]
    exact (hH.comp (((hPath r hrm).comp measurable_snd).prodMk measurable_fst)).indicator
      ((hLive _ hrm).preimage measurable_snd)
  have hYb (v : ℝ≥0) (ω : Ω) : ‖Y v ω‖ ≤ ‖g‖ := by
    change ‖(live (fun z => r z+v)).indicator (fun z => g (X.path (r z+v) z)) ω‖ ≤ ‖g‖
    by_cases hw : ω ∈ live (fun z => r z+v)
    · rw [indicator_of_mem hw]
      exact g.norm_coe_le_norm _
    · rw [indicator_of_notMem hw,norm_zero]
      exact norm_nonneg g
  have hZb (v : ℝ≥0) (ω : Ω) : ‖Z v ω‖ ≤ ‖g‖ := by
    change ‖(live r).indicator (fun z => H (X.path (r z) z,v)) ω‖ ≤ ‖g‖
    by_cases hw : ω ∈ live r
    · rw [indicator_of_mem hw]
      exact F.norm_integral_realStartKernel_le R D L hb hρ hnoise hNull (X.path (r ω) ω,v) g
    · rw [indicator_of_notMem hw,norm_zero]
      exact norm_nonneg g
  have hYc : ∀ᵐ ω ∂P, ∀ v, Tendsto (fun n => Y (upwardTimeGrid n v) ω) atTop (𝓝 (Y v ω)) := by
    filter_upwards [X.path_push_continuousAt_before_lifetime] with ω hc v
    have hv := (upwardTimeGrid_tendsto v).const_add (r ω)
    have hu (n : ℕ) : r ω+v ≤ r ω+upwardTimeGrid n v :=
      add_le_add_right (upwardTimeGrid_bounds n v).1 _
    simpa only [Y,live,indicator_apply,mem_ofPred_eq] using
      strictLifetimeObservation_tendsto_of_upper (fun s hs => (hc s hs).1) g hv hu
  have hZc : ∀ᵐ ω ∂P, ∀ v, Tendsto (fun n => Z (upwardTimeGrid n v) ω) atTop (𝓝 (Z v ω)) := by
    apply Eventually.of_forall
    intro ω v
    by_cases hw : ω ∈ live r
    · simpa only [Z,indicator_of_mem hw,H] using
        F.tendsto_integral_realStartKernel_of_upper R D L hb hρ hnoise hNull
          (X.path (r ω) ω) g (upwardTimeGrid_tendsto v) (fun n => (upwardTimeGrid_bounds n v).1)
    · simp only [Z,indicator_of_notMem hw]
      exact tendsto_const_nhds
  have hFix (v : ℝ≥0) {G : Set Ω} (hG : MeasurableSet[hr.measurableSpace] G) :
      (∫ ω in G, Y v ω ∂P) = ∫ ω in G, Z v ω ∂P := by
    have hv : Measurable (fun ω => r ω+v) := hrm.add measurable_const
    have hObs := hPath (fun ω => r ω+v) hv
    have hSurvive := hLive (fun ω => r ω+v) hv
    let ν := Measure.map (fun ω => X.path (r ω) ω) (P.restrict (G ∩ live r))
    let Kv : Kernel ℝ ℝ := K.comap (fun y => (y,v)) (measurable_id.prodMk measurable_const)
    let : IsFiniteMeasure ν := by dsimp only [ν]; infer_instance
    let J : Kernel Unit ℝ := Kernel.const Unit ν
    let : IsFiniteKernel Kv :=
      ⟨⟨1,ENNReal.one_lt_top,fun y => F.realStartKernel_mass_le_one hNull R D L hb hρ hnoise (y,v)⟩⟩
    have hg : Integrable (fun y => g y) ((Kv ∘ₖ J) ()) :=
      (integrable_const ‖g‖).mono' g.continuous.measurable.aestronglyMeasurable
        (Eventually.of_forall g.norm_coe_le_norm)
    have hBind := Kernel.integral_comp (κ := J) (η := Kv) (a := ()) hg
    have hShift := F.restart_of_finite_stoppingTime hNull R D L hb hρ hnoise x hr v hG
    change Measure.map (fun ω => X.path (r ω+v) ω) (P.restrict (G ∩ live (fun ω => r ω+v))) =
      (Kv ∘ₖ J) () at hShift
    calc
      _ = ∫ y, g y ∂Measure.map (fun ω => X.path (r ω+v) ω) (P.restrict (G ∩ live (fun ω => r ω+v))) := by
        rw [integral_map hObs.aemeasurable g.continuous.aestronglyMeasurable]
        rw [show Y v = (live (fun ω => r ω+v)).indicator (fun ω => g (X.path (r ω+v) ω)) from rfl,
          integral_indicator hSurvive,Measure.restrict_restrict hSurvive,inter_comm]
      _ = ∫ y, g y ∂(Kv ∘ₖ J) () := by rw [hShift]
      _ = ∫ y, H (y,v) ∂ν := hBind
      _ = _ := by
        rw [show Z v = (live r).indicator (fun ω => H (X.path (r ω) ω,v)) from rfl,
          integral_indicator (hLive _ hrm),Measure.restrict_restrict (hLive _ hrm),inter_comm]
        exact integral_map (hPath r hrm).aemeasurable
          (hH.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have he := integral_eq_of_measurable_elapsed_time hr.measurableSpace_le Y Z hY hZ ‖g‖
    hYb hZb hYc hZc hFix q hq hA
  have hTerminal : MeasurableSet (live (fun ω => r ω+q ω)) := hLive _ (hrm.add hqm)
  have hCurrent : MeasurableSet (live r) := hLive _ hrm
  have hy : (fun ω => Y (q ω) ω) =
      (live (fun ω => r ω+q ω)).indicator (fun ω => g (X.path (r ω+q ω) ω)) := by
    funext ω
    simp only [Y,live,indicator_apply,mem_ofPred_eq]
  have hz : (fun ω => Z (q ω) ω) =
      (live r).indicator (fun ω => H (X.path (r ω) ω,q ω)) := by
    funext ω
    simp only [Z,indicator_apply]
  rw [hy,hz,integral_indicator hTerminal,integral_indicator hCurrent,
    Measure.restrict_restrict hTerminal,Measure.restrict_restrict hCurrent,
    Set.inter_comm (live (fun ω => r ω+q ω)) A,Set.inter_comm (live r) A] at he
  exact he

include hNull R D hb hρ hnoise in
/-- The observation at a stopped-measurable elapsed time has the actual
mixture kernel with state and elapsed time as its joint input. -/
theorem restart_of_finite_stoppingTime_elapsed
    (x : ↑(insert wall I : Set ℝ)) {r : Ω → ℝ≥0}
    (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)))
    (q : Ω → ℝ≥0) (hq : Measurable[hr.measurableSpace] q)
    {A : Set Ω} (hA : MeasurableSet[hr.measurableSpace] A) :
    let X := F.actual x
    Measure.map (fun ω => X.path (r ω+q ω) ω) (P.restrict (A ∩
      {ω | ((r ω+q ω : ℝ≥0) : WithTop ℝ≥0) < X.lifetime ω})) =
      (Measure.map (fun ω => (X.path (r ω) ω,q ω)) (P.restrict (A ∩
        {ω | (r ω : WithTop ℝ≥0) < X.lifetime ω}))).bind (F.realStartKernel hNull R D L hb hρ hnoise) := by
  let X := F.actual x
  let rt (ω : Ω) := r ω+q ω
  let Y (ω : Ω) := X.path (rt ω) ω
  let Z (ω : Ω) := (X.path (r ω) ω,q ω)
  let G := A ∩ {ω | (rt ω : WithTop ℝ≥0) < X.lifetime ω}
  let U := A ∩ {ω | (r ω : WithTop ℝ≥0) < X.lifetime ω}
  let ν := Measure.map Z (P.restrict U)
  let : IsFiniteMeasure ν := by dsimp only [ν]; infer_instance
  let K := F.realStartKernel hNull R D L hb hρ hnoise
  let J : Kernel Unit (ℝ × ℝ≥0) := Kernel.const Unit ν
  let : IsFiniteKernel K := ⟨⟨1,ENNReal.one_lt_top,F.realStartKernel_mass_le_one hNull R D L hb hρ hnoise⟩⟩
  have hrm : Measurable r := stopping_time_nnreal_measurable hr
  have hqm : Measurable q := hq.mono hr.measurableSpace_le le_rfl
  have hY : Measurable Y := X.measurable_path_observation rt (hrm.add hqm)
  have hZ : Measurable Z := (X.measurable_path_observation r hrm).prodMk hqm
  change Measure.map Y (P.restrict G) = (K ∘ₖ J) ()
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  have hgi : Integrable (fun y => g y) ((K ∘ₖ J) ()) := (integrable_const ‖g‖).mono'
    g.continuous.measurable.aestronglyMeasurable (Eventually.of_forall g.norm_coe_le_norm)
  have hgK : StronglyMeasurable (fun p => ∫ y, g y ∂K p) :=
    g.continuous.measurable.stronglyMeasurable.integral_kernel
  calc
    _ = ∫ ω in G, g (Y ω) ∂P := integral_map hY.aemeasurable g.continuous.aestronglyMeasurable
    _ = ∫ ω in U, (∫ y, g y ∂K (Z ω)) ∂P :=
      F.integral_restart_of_finite_stoppingTime_elapsed hNull R D L hb hρ hnoise x hr q hq hA g
    _ = ∫ p, (∫ y, g y ∂K p) ∂ν := (integral_map hZ.aemeasurable hgK.aestronglyMeasurable).symm
    _ = _ := (Kernel.integral_comp (κ := J) (η := K) (a := ()) hgi).symm

end InterlacingDiffusions.Stochastic.ScalarStartLaw.OneWallLifetimeKernelFamily
