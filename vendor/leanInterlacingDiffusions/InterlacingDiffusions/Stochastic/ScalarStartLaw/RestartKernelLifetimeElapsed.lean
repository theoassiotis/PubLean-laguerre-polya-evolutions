module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeAtomless
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Restart tests at a finite stopping time with a stopped-measurable elapsed
observation time. Upper time grids retain strict killing at an exact hit. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Topology ProbabilityTheory BoundedContinuousFunction
open LaguerreGeneral.Internal
open InterlacingDiffusions.Stochastic

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {I : Set ℝ} {c : ℝ} {E : ScalarInteriorExhaustion I c}
    (F : LifetimeScalarKernelFamily a b E hB ℱ hBa hind) (R : ScalarDiffusionRegularOn a b I)

/-- The actual killed transition sends a bounded continuous test to a
uniformly bounded evaluation at every real state and nonnegative time. -/
theorem norm_integral_realStartKernel_le (q : ℝ × ℝ≥0) (g : ℝ →ᵇ ℝ) :
    ‖∫ y, g y ∂F.realStartKernel R q‖ ≤ ‖g‖ := by
  let μ := F.realStartKernel R q
  let : IsFiniteMeasure μ := ⟨(F.realStartKernel_mass_le_one R q).trans_lt ENNReal.one_lt_top⟩
  have hμ : μ.real univ ≤ 1 := by
    rw [measureReal_def, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top (F.realStartKernel_mass_le_one R q)
  exact (norm_integral_le_of_norm_le_const (μ := μ)
    (Eventually.of_forall g.norm_coe_le_norm)).trans (mul_le_of_le_one_right (norm_nonneg _) hμ)

/-- A bounded continuous test of the actual lifetime-killed future at a
stopped-measurable elapsed time. The stopped event and strict lifetime events
are retained on both sides. -/
theorem integral_restart_of_finite_stoppingTime_elapsed
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (x : I) {r : Ω → ℝ≥0} (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)))
    (q : Ω → ℝ≥0) (hq : Measurable[hr.measurableSpace] q)
    {A : Set Ω} (hA : MeasurableSet[hr.measurableSpace] A) (g : ℝ →ᵇ ℝ) :
    let X := F.interior x
    (∫ ω in A ∩ {ω | ((r ω+q ω : ℝ≥0) : WithTop ℝ≥0) < X.lifetime ω},
      g (X.path (r ω+q ω) ω) ∂P) =
      ∫ ω in A ∩ {ω | (r ω : WithTop ℝ≥0) < X.lifetime ω},
        (∫ y, g y ∂F.realStartKernel R (X.path (r ω) ω,q ω)) ∂P := by
  let X := F.interior x
  let live (u : Ω → ℝ≥0) := {ω | (u ω : WithTop ℝ≥0) < X.lifetime ω}
  let H (p : ℝ × ℝ≥0) := ∫ y, g y ∂F.realStartKernel R p
  let Y (v : Ω → ℝ≥0) := (live (fun ω => r ω+v ω)).indicator (fun ω => g (X.path (r ω+v ω) ω))
  let Z (v : Ω → ℝ≥0) := (live r).indicator (fun ω => H (X.path (r ω) ω,v ω))
  have hrm : Measurable r := stopping_time_nnreal_measurable hr
  have hqm : Measurable q := hq.mono hr.measurableSpace_le le_rfl
  have hAm : MeasurableSet A := hr.measurableSpace_le _ hA
  have hHm : Measurable H := g.continuous.measurable.stronglyMeasurable.integral_kernel.measurable
  have hLive (v : Ω → ℝ≥0) (hv : Measurable v) : MeasurableSet (live v) :=
    measurableSet_lt (WithTop.continuous_coe.measurable.comp hv) X.lifetime_isStoppingTime.measurable'
  have hJoint : Measurable (fun p : ℝ≥0 × Ω => X.path p.1 p.2) := X.path_joint_measurable
  have hPath (v : Ω → ℝ≥0) (hv : Measurable v) : Measurable (fun ω => X.path (v ω) ω) := by
    have hm : Measurable (fun ω => (v ω,ω)) := hv.prodMk measurable_id
    change Measurable ((fun p : ℝ≥0 × Ω => X.path p.1 p.2) ∘ fun ω => (v ω,ω))
    exact hJoint.comp hm
  have hYm (v : Ω → ℝ≥0) (hv : Measurable v) : Measurable (Y v) :=
    (g.continuous.measurable.comp (hPath _ (hrm.add hv))).indicator (hLive _ (hrm.add hv))
  have hZm (v : Ω → ℝ≥0) (hv : Measurable v) : Measurable (Z v) :=
    (hHm.comp ((hPath r hrm).prodMk hv)).indicator (hLive _ hrm)
  have hYBound (v : Ω → ℝ≥0) (ω : Ω) : ‖Y v ω‖ ≤ ‖g‖ := by
    by_cases hw : ω ∈ live (fun ω => r ω+v ω)
    · simpa only [Y, indicator_of_mem hw] using g.norm_coe_le_norm (X.path (r ω+v ω) ω)
    · simp only [Y, indicator_of_notMem hw, norm_zero, norm_nonneg]
  have hZBound (v : Ω → ℝ≥0) (ω : Ω) : ‖Z v ω‖ ≤ ‖g‖ := by
    by_cases hw : ω ∈ live r
    · simpa only [Z, indicator_of_mem hw] using F.norm_integral_realStartKernel_le R (X.path (r ω) ω,v ω) g
    · simp only [Z, indicator_of_notMem hw, norm_zero, norm_nonneg]
  have hFix (v : ℝ≥0) {D : Set Ω} (hD : MeasurableSet[hr.measurableSpace] D) :
      (∫ ω in D, Y (fun _ => v) ω ∂P) = ∫ ω in D, Z (fun _ => v) ω ∂P := by
    have hv : Measurable (fun ω => r ω+v) := hrm.add measurable_const
    have hObs := hPath (fun ω => r ω+v) hv
    have hSurvive := hLive (fun ω => r ω+v) hv
    let ν := Measure.map (fun ω => X.path (r ω) ω) (P.restrict (D ∩ live r))
    let K : Kernel ℝ ℝ := (F.realStartKernel R).comap (fun y => (y,v)) (measurable_id.prodMk measurable_const)
    let : IsFiniteMeasure ν := by dsimp only [ν]; infer_instance
    let L : Kernel Unit ℝ := Kernel.const Unit ν
    let : IsFiniteKernel K := ⟨⟨1,ENNReal.one_lt_top,fun y => F.realStartKernel_mass_le_one R (y,v)⟩⟩
    have hg : Integrable (fun y => g y) ((K ∘ₖ L) ()) :=
      (integrable_const ‖g‖).mono' g.continuous.measurable.aestronglyMeasurable
        (Eventually.of_forall g.norm_coe_le_norm)
    have hBind := Kernel.integral_comp (κ := L) (η := K) (a := ()) hg
    have hShift := F.restart_of_finite_stoppingTime R hNull x hr v hD
    change Measure.map (fun ω => X.path (r ω+v) ω) (P.restrict (D ∩ live (fun ω => r ω+v))) =
      (K ∘ₖ L) () at hShift
    calc
      _ = ∫ y, g y ∂Measure.map (fun ω => X.path (r ω+v) ω) (P.restrict (D ∩ live (fun ω => r ω+v))) := by
        rw [integral_map hObs.aemeasurable g.continuous.aestronglyMeasurable]
        rw [show Y (fun _ => v) = (live (fun ω => r ω+v)).indicator
          (fun ω => g (X.path (r ω+v) ω)) from rfl, integral_indicator hSurvive,
          Measure.restrict_restrict hSurvive, inter_comm]
      _ = ∫ y, g y ∂(K ∘ₖ L) () := by rw [hShift]
      _ = ∫ y, H (y,v) ∂ν := hBind
      _ = _ := by
        rw [show Z (fun _ => v) = (live r).indicator (fun ω => H (X.path (r ω) ω,v)) from rfl,
          integral_indicator (hLive _ hrm), Measure.restrict_restrict (hLive _ hrm), inter_comm]
        exact integral_map (hPath r hrm).aemeasurable
          (hHm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  let qn (n : ℕ) := fun ω => upwardTimeGrid n (q ω)
  have hGrid (n : ℕ) : Measurable (upwardTimeGrid n) := by
    apply measurable_of_Iic
    intro v
    have he : upwardTimeGrid n ⁻¹' Iic v =
        Iic ((Nat.floor (v*((n : ℝ≥0)+1)) : ℝ≥0)/((n : ℝ≥0)+1)) :=
      Set.ext (fun s => upwardTimeGrid_le_iff n s v)
    rw [he]
    exact measurableSet_Iic
  have hqn (n : ℕ) : Measurable (qn n) := (hGrid n).comp hqm
  have hStep (n : ℕ) : (∫ ω in A, Y (qn n) ω ∂P) = ∫ ω in A, Z (qn n) ω ∂P := by
    let J := Set.range (qn n)
    have hCnt : Countable J := by
      apply Set.Countable.to_subtype
      apply (countable_range (fun j : ℕ => (j : ℝ≥0)/((n : ℝ≥0)+1))).mono
      rintro _ ⟨ω,rfl⟩
      exact ⟨Nat.ceil (((n : ℝ≥0)+1)*q ω),rfl⟩
    let : Countable J := hCnt
    let D (j : J) := A ∩ {ω | qn n ω = j.val}
    have hGrid' : Measurable[hr.measurableSpace] (qn n) := (hGrid n).comp hq
    have hD (j : J) : MeasurableSet[hr.measurableSpace] (D j) :=
      hA.inter (hGrid' (measurableSet_singleton j.val))
    have hDm (j : J) := hr.measurableSpace_le _ (hD j)
    have hDis : Pairwise (Disjoint on D) := by
      intro i j hij
      apply Set.disjoint_left.mpr
      intro ω hi hj
      exact hij (Subtype.ext (hi.2.symm.trans hj.2))
    have hUnion : ⋃ j, D j = A := by
      ext ω
      simp only [mem_iUnion, D, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun ⟨_,ha,_⟩ => ha, fun ha => ⟨⟨qn n ω,mem_range_self ω⟩,ha,rfl⟩⟩
    have hYi : Integrable (Y (qn n)) P := (integrable_const ‖g‖).mono'
      (hYm _ (hqn n)).aestronglyMeasurable (Eventually.of_forall (hYBound _))
    have hZi : Integrable (Z (qn n)) P := (integrable_const ‖g‖).mono'
      (hZm _ (hqn n)).aestronglyMeasurable (Eventually.of_forall (hZBound _))
    rw [← hUnion, integral_iUnion hDm hDis hYi.integrableOn, integral_iUnion hDm hDis hZi.integrableOn]
    apply tsum_congr
    intro j
    calc
      _ = ∫ ω in D j, Y (fun _ => j.val) ω ∂P := by
        apply setIntegral_congr_fun (hDm j)
        intro ω hω
        have he : qn n ω = j.val := hω.2
        simp only [Y, indicator_apply, live, mem_ofPred_eq, he]
      _ = ∫ ω in D j, Z (fun _ => j.val) ω ∂P := hFix j.val (hD j)
      _ = _ := by
        apply setIntegral_congr_fun (hDm j)
        intro ω hω
        have he : qn n ω = j.val := hω.2
        simp only [Z, indicator_apply, he]
  have hYlim : ∀ᵐ ω ∂P, Tendsto (fun n => Y (qn n) ω) atTop (𝓝 (Y q ω)) := by
    filter_upwards [X.path_continuousAt_before_lifetime] with ω hX
    let t := r ω+q ω
    have ht : Tendsto (fun n => r ω+qn n ω) atTop (𝓝 t) := (upwardTimeGrid_tendsto (q ω)).const_add _
    by_cases hw : ω ∈ live (fun ω => r ω+q ω)
    · rw [show Y q ω = g (X.path t ω) from indicator_of_mem hw _]
      apply ((g.continuous.continuousAt.comp (hX t hw)).tendsto.comp ht).congr'
      have hTime : {u : ℝ≥0 | (u : WithTop ℝ≥0) < X.lifetime ω} ∈ 𝓝 t :=
        (isOpen_lt WithTop.continuous_coe continuous_const).mem_nhds hw
      filter_upwards [ht.eventually hTime] with n hn
      have hb : ω ∈ live (fun ω => r ω+qn n ω) := hn
      change g (X.path (r ω+qn n ω) ω) = Y (qn n) ω
      exact (indicator_of_mem hb (fun z => g (X.path (r z+qn n z) z))).symm
    · rw [show Y q ω = 0 from indicator_of_notMem hw _]
      apply tendsto_const_nhds.congr
      intro n
      have hle : t ≤ r ω+qn n ω := add_le_add_right (upwardTimeGrid_bounds n (q ω)).1 _
      have hn : ω ∉ live (fun ω => r ω+qn n ω) := fun h =>
        hw ((WithTop.coe_le_coe.mpr hle).trans_lt h)
      exact (indicator_of_notMem hn _).symm
  have hZlim (ω : Ω) : Tendsto (fun n => Z (qn n) ω) atTop (𝓝 (Z q ω)) := by
    by_cases hw : ω ∈ live r
    · simp only [Z, indicator_of_mem hw, H]
      exact ((F.continuous_integral_realStartKernel R (fun N _ hN => hNull N hN)
        (X.path (r ω) ω) g).tendsto _).comp (upwardTimeGrid_tendsto (q ω))
    · simp only [Z, indicator_of_notMem hw]
      exact tendsto_const_nhds
  have hL := tendsto_integral_of_dominated_convergence (μ := P.restrict A) (fun _ => ‖g‖)
    (fun n => (hYm _ (hqn n)).aestronglyMeasurable) (integrable_const ‖g‖)
    (fun n => Eventually.of_forall (hYBound _)) (ae_restrict_of_ae hYlim)
  have hR := tendsto_integral_of_dominated_convergence (μ := P.restrict A) (fun _ => ‖g‖)
    (fun n => (hZm _ (hqn n)).aestronglyMeasurable) (integrable_const ‖g‖)
    (fun n => Eventually.of_forall (hZBound _)) (Eventually.of_forall hZlim)
  have he : (∫ ω in A, Y q ω ∂P) = ∫ ω in A, Z q ω ∂P :=
    tendsto_nhds_unique hL (hR.congr fun n => (hStep n).symm)
  have hTerminal : MeasurableSet (live (fun ω => r ω+q ω)) := hLive _ (hrm.add hqm)
  have hCurrent : MeasurableSet (live r) := hLive _ hrm
  rw [show Y q = (live (fun ω => r ω+q ω)).indicator (fun ω => g (X.path (r ω+q ω) ω)) from rfl,
    show Z q = (live r).indicator (fun ω => H (X.path (r ω) ω,q ω)) from rfl,
    integral_indicator hTerminal, integral_indicator hCurrent,
    Measure.restrict_restrict hTerminal, Measure.restrict_restrict hCurrent,
    Set.inter_comm (live (fun ω => r ω+q ω)) A, Set.inter_comm (live r) A] at he
  exact he

end InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily
