module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeElapsedLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelLifetimeHit

/-! The actual stopped hit comparison for arbitrary bounded measurable tests. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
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

/-- A stopped hit controls the difference of two actual killed tests by the
temporal test variation at the hit state and the missed-hit probability. -/
theorem norm_boundedTest_sub_le_of_hit
    (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)
    (x y : I) {t δ : ℝ≥0} (hδt : δ ≤ t) (g : ℝ → ℝ) (hg : Measurable g)
    {C ε : ℝ} (hC : 0 ≤ C) (hB : ∀ z, ‖g z‖ ≤ C) (hε : 0 ≤ ε)
    (hClose : ∀ v ≤ δ, ‖(∫ z, g z ∂F.realStartKernel R (x.val,t-v)) -
      (∫ z, g z ∂F.realStartKernel R (x.val,t))‖ ≤ ε)
    {r : Ω → ℝ≥0} (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)))
    {D : Set Ω} (hD : MeasurableSet[hr.measurableSpace] D)
    (hCap : ∀ ω, r ω ≤ δ)
    (hHit : ∀ᵐ ω ∂P, ω ∈ D → (r ω : WithTop ℝ≥0) < (F.interior y).lifetime ω ∧
      (F.interior y).path (r ω) ω = x.val) :
    ‖(∫ z, g z ∂F.realStartKernel R (y.val,t)) - (∫ z, g z ∂F.realStartKernel R (x.val,t))‖ ≤
      ε + 2 * C * P.real Dᶜ := by
  let X := F.interior y
  let alive (v : Ω → ℝ≥0) := {ω | (v ω : WithTop ℝ≥0) < X.lifetime ω}
  let Y := (alive (fun _ => t)).indicator (fun ω => g (X.path t ω))
  let H (v : ℝ≥0) := ∫ z, g z ∂F.realStartKernel R (x.val,v)
  let q := fun ω => t-r ω
  have hD' : MeasurableSet D := hr.measurableSpace_le _ hD
  have hRm := stopping_time_nnreal_stopped_measurable hr
  have hq : Measurable[hr.measurableSpace] q := by
    let : MeasurableSpace Ω := hr.measurableSpace
    exact measurable_const.sub hRm
  have hEqTime (ω : Ω) : r ω+q ω = t := add_tsub_cancel_of_le ((hCap ω).trans hδt)
  have hAlive : MeasurableSet (alive (fun _ => t)) := ℱ.le t _ (X.survival_measurableSet t)
  have hYBound (ω : Ω) : ‖Y ω‖ ≤ C := by
    by_cases hω : ω ∈ alive (fun _ => t)
    · simpa only [Y, indicator_of_mem hω] using hB (X.path t ω)
    · simpa only [Y, indicator_of_notMem hω, norm_zero] using hC
  have hXm : Measurable (X.path t) := ((X.path_adapted t).mono (ℱ.le t)).measurable
  have hYm : Measurable Y := (hg.comp hXm).indicator hAlive
  have hYi : Integrable Y P := (integrable_const C).mono' hYm.aestronglyMeasurable
    (Eventually.of_forall hYBound)
  have hHBound (v : ℝ≥0) : ‖H v‖ ≤ C := by
    let μ := F.realStartKernel R (x.val,v)
    let : IsFiniteMeasure μ := ⟨(F.realStartKernel_mass_le_one R (x.val,v)).trans_lt ENNReal.one_lt_top⟩
    exact norm_integral_subprobability_le μ (F.realStartKernel_mass_le_one R (x.val,v)) hC hB
  have hHi : Integrable (fun ω => H (q ω)) P := by
    have hm : Measurable (fun p => ∫ z, g z ∂F.realStartKernel R p) :=
      hg.stronglyMeasurable.integral_kernel.measurable
    have hq' : Measurable q := hq.mono hr.measurableSpace_le le_rfl
    have hp : Measurable (fun ω => (x.val,q ω)) := measurable_const.prodMk hq'
    refine (integrable_const C).mono' ?_ (Eventually.of_forall fun ω => hHBound (q ω))
    exact (hm.comp hp).aestronglyMeasurable
  have hAll : (∫ ω, Y ω ∂P) = ∫ z, g z ∂F.realStartKernel R (y.val,t) := by
    change (∫ ω, (alive (fun _ => t)).indicator (fun ω => g (X.path t ω)) ω ∂P) = _
    rw [integral_indicator hAlive, F.realStartKernel_apply_of_mem R _ y.property, ScalarInteriorFamily.killedLaw,
      integral_map hXm.aemeasurable hg.aestronglyMeasurable]
  have hGood : (∫ ω in D, Y ω ∂P) = ∫ ω in D, H (q ω) ∂P := by
    have he := F.integral_restart_of_finite_stoppingTime_elapsed_bounded R hNull y hr q hq hD g hg C hB
    simp_rw [hEqTime] at he
    have hRestrict : D ∩ alive r =ᵐ[P] D := by
      filter_upwards [hHit] with ω hω
      exact propext ⟨fun h : ω ∈ D ∩ alive r => h.1, fun h => ⟨h,(hω h).1⟩⟩
    have hBegin : (∫ ω in D, Y ω ∂P) =
        ∫ ω in D ∩ alive (fun _ => t), g (X.path t ω) ∂P := by
      change (∫ ω in D, (alive (fun _ => t)).indicator (fun ω => g (X.path t ω)) ω ∂P) = _
      rw [integral_indicator hAlive, Measure.restrict_restrict hAlive, inter_comm]
    rw [hBegin]
    refine he.trans ?_
    rw [Measure.restrict_congr_set hRestrict]
    apply integral_congr_ae
    apply (ae_restrict_iff' hD').mpr
    filter_upwards [hHit] with ω hω hw
    change (∫ z, g z ∂F.realStartKernel R (X.path (r ω) ω,q ω)) = H (q ω)
    rw [(hω hw).2]
  let Z (ω : Ω) := Y ω - H t
  have hZi : Integrable Z P := hYi.sub (integrable_const _)
  have hSplit := integral_add_compl hD' hZi
  have hTotal : (∫ ω, Z ω ∂P) = (∫ z, g z ∂F.realStartKernel R (y.val,t)) - H t := by
    change (∫ ω, Y ω - H t ∂P) = _
    rw [integral_sub hYi (integrable_const _), hAll, integral_const, probReal_univ, one_smul]
  have hInside : ‖∫ ω in D, Z ω ∂P‖ ≤ ε := by
    have he : (∫ ω in D, Z ω ∂P) = ∫ ω in D, H (q ω) - H t ∂P := by
      change (∫ ω in D, Y ω - H t ∂P) = _
      rw [integral_sub hYi.integrableOn (integrable_const _),
        integral_sub hHi.integrableOn (integrable_const _), hGood]
    rw [he]
    have hBound : ‖∫ ω in D, H (q ω) - H t ∂P‖ ≤ ε * P.real D :=
      norm_setIntegral_le_of_norm_le_const (measure_lt_top P D) (fun ω _ => hClose _ (hCap ω))
    have hMass : P.real D ≤ 1 := by
      rw [← probReal_univ (μ := P)]
      exact measureReal_mono (subset_univ _)
    exact hBound.trans (mul_le_of_le_one_right hε hMass)
  have hOutside : ‖∫ ω in Dᶜ, Z ω ∂P‖ ≤ 2 * C * P.real Dᶜ := by
    apply norm_setIntegral_le_of_norm_le_const (measure_lt_top P Dᶜ)
    intro ω _
    have hb := (norm_sub_le (Y ω) (H t)).trans (add_le_add (hYBound ω) (hHBound t))
    simpa only [Z, two_mul] using hb
  rw [← hTotal, ← hSplit]
  exact (norm_add_le _ _).trans (add_le_add hInside hOutside)

end InterlacingDiffusions.Stochastic.ScalarStartLaw.LifetimeScalarKernelFamily
