module

public import InterlacingDiffusions.Stochastic.YamadaWatanabeLocal
import Mathlib.Tactic

/-! Localization of actual reflected scalar YW uniqueness. The raw closed-exit
prefix is used only with the checked countable-approximation stopped means;
no exact stopping-time assertion from merely a.e. continuous paths is made. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {lower upper : Ω → C(ℝ≥0, ℝ)}

local notation "LocalSol" => ReflectedSolution P B hB ℱ hBa hind σ b lower upper

/-- Literal sensor controlling both the actual gap and its noise difference. -/
def ywGapSensor (σ : ℝ → ℝ) (X Y : ℝ≥0 → Ω → ℝ) (n : ℕ) : ℝ≥0 → Ω → ℝ :=
  fun t ω => (n + 1 : ℝ) - (|X t ω - Y t ω| + |σ (X t ω) - σ (Y t ω)|)

/-- Scalar instance of the checked countable-clock evaluation argument in
Laguerre `ClosedExitStoppedProcessControl`, without a vector wrapper. -/
theorem closed_exit_stopped_scalar_aestronglyMeasurable
    (q : ℝ≥0 → Ω → ℝ) (hqa : StronglyAdapted ℱ q)
    (hqc : ∀ᵐ ω ∂P, Continuous (fun t => q t ω))
    (X : ℝ≥0 → Ω → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (T t : ℝ≥0) :
    AEStronglyMeasurable (fun ω => X (min t (boundedClosedExitTime q T ω)) ω) P := by
  have hm (k : ℕ) : Measurable (fun ω => X (min t (prefixGridExitTime q T k ω)) ω) := by
    have h := measurable_countable_clock_evaluation
      (fun (r : WithTop ℝ≥0) ω => X (min t r.untopA) ω)
      (fun r => ((hXa _).mono (ℱ.le _)).measurable)
      (fun ω => (prefixGridExitTime q T k ω : WithTop ℝ≥0))
      ((prefixGridExitTime_measurable ℱ q hqa T k).mono (ℱ.le T) le_rfl)
      (prefixGridExitTime_countable q T k)
    simpa only [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe] using h
  apply aestronglyMeasurable_of_tendsto_ae atTop
    (fun k => (hm k).stronglyMeasurable.aestronglyMeasurable)
  filter_upwards [hqc, hXc] with ω hq hx
  exact (hx.tendsto _).comp (tendsto_const_nhds.min (prefixGridExitTime_tendsto q T ω hq))

private theorem yw_sensor_nonneg_through (q : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω)
    (hc : Continuous (fun t => q t ω)) (h0 : 0 ≤ q 0 ω) (s : ℝ≥0)
    (hs : s ≤ boundedClosedExitTime q T ω) : 0 ≤ q s ω := by
  by_cases hr : boundedClosedExitTime q T ω = 0
  · have hs0 : s = 0 := le_antisymm (hr ▸ hs) bot_le
    simpa only [hs0] using h0
  have hm : MapsTo (fun r => q r ω) (Ico 0 (boundedClosedExitTime q T ω)) (Ici 0) :=
    fun r hr => (boundedClosedExitTime_before q T ω r hr.2).le
  apply hm.closure_left hc isClosed_Ici
  rw [closure_Ico (Ne.symm hr)]
  exact ⟨bot_le, hs⟩

theorem ywGapSensor_adapted (S R : LocalSol) (n : ℕ) :
    StronglyAdapted ℱ (ywGapSensor σ S.path R.path n) := fun t =>
  stronglyMeasurable_const.sub
    ((continuous_abs.comp_stronglyMeasurable ((S.adapted t).sub (R.adapted t))).add
      (continuous_abs.comp_stronglyMeasurable ((S.noise_adapted t).sub (R.noise_adapted t))))

theorem ywGapSensor_continuous (S R : LocalSol) (n : ℕ) :
    ∀ᵐ ω ∂P, Continuous (fun t => ywGapSensor σ S.path R.path n t ω) := by
  filter_upwards [S.continuous_path, R.continuous_path, S.noise_continuous, R.noise_continuous] with
    ω hs hr hσs hσr
  exact continuous_const.sub ((hs.sub hr).abs.add (hσs.sub hσr).abs)

/-- Actual gap and noise bounds hold through the raw closed exit on the good
common-initial event. No bad-sample positivity premise is required. -/
theorem ywGapSensor_prefix_bounds (S R : LocalSol) (h0 : S.path 0 =ᵐ[P] R.path 0)
    (n : ℕ) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ s, s ≤ boundedClosedExitTime (ywGapSensor σ S.path R.path n) T ω →
      |S.path s ω - R.path s ω| ≤ (n + 1 : ℝ) ∧
      |σ (S.path s ω) - σ (R.path s ω)| ≤ (n + 1 : ℝ) := by
  filter_upwards [ywGapSensor_continuous S R n, h0] with ω hc hz
  have hq0 : 0 ≤ ywGapSensor σ S.path R.path n 0 ω := by
    simp only [ywGapSensor, hz, sub_self, abs_zero, zero_add, sub_zero]
    positivity
  intro s hs
  have hq := yw_sensor_nonneg_through _ T ω hc hq0 s hs
  dsimp only [ywGapSensor] at hq
  constructor <;> linarith [abs_nonneg (S.path s ω - R.path s ω),
    abs_nonneg (σ (S.path s ω) - σ (R.path s ω))]

/-- Every finite continuous pair of paths eventually avoids the literal
localizing exit on that finite horizon. -/
theorem ywGapSensor_eventually_no_exit (S R : LocalSol) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∃ n : ℕ, boundedClosedExitTime (ywGapSensor σ S.path R.path n) T ω = T := by
  filter_upwards [S.continuous_path, R.continuous_path, S.noise_continuous, R.noise_continuous] with
    ω hs hr hσs hσr
  have hgc := (hs.sub hr).abs.add (hσs.sub hσr).abs
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn hgc.continuousOn
  obtain ⟨n, hn⟩ := exists_nat_gt C
  refine ⟨n, ?_⟩
  apply le_antisymm (boundedClosedExitTime_le _ _ _) ?_
  by_contra h
  have ht : boundedClosedExitTime (ywGapSensor σ S.path R.path n) T ω < T := lt_of_not_ge h
  have hqc : Continuous (fun t => ywGapSensor σ S.path R.path n t ω) := continuous_const.sub hgc
  have htouch := boundedClosedExitTime_touch _ T ω hqc ht
  have hc := hC (boundedClosedExitTime (ywGapSensor σ S.path R.path n) T ω) ⟨bot_le, ht.le⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))] at hc
  dsimp only [ywGapSensor] at htouch
  simp only [Pi.add_apply, Pi.sub_apply] at hc
  linarith only [htouch, hc, hn]

set_option backward.isDefEq.respectTransparency false in
/-- Actual stopped L¹ control, derived from local Itô and genuine clipped
martingale stopped means. The common initial state may be unbounded. -/
theorem reflected_stopped_l1_bound (S R : LocalSol) {D₀ : Set ℝ}
    (F : YWTestFamilyOn σ D₀)
    (hSD : ∀ᵐ ω ∂P, ∀ t, S.path t ω ∈ D₀)
    (hRD : ∀ᵐ ω ∂P, ∀ t, R.path t ω ∈ D₀)
    (L : ℝ≥0) (hb : LipschitzOnWith L b D₀) (h0 : S.path 0 =ᵐ[P] R.path 0)
    (m n : ℕ) (T t : ℝ≥0) (ht : t ≤ T) :
    (∫ ω, |S.path (min t (boundedClosedExitTime (ywGapSensor σ S.path R.path n) T ω)) ω -
      R.path (min t (boundedClosedExitTime (ywGapSensor σ S.path R.path n) T ω)) ω| ∂P) ≤
    ((F.correction m : ℝ) * (T : ℝ) + (F.error m : ℝ)) * Real.exp ((L : ℝ) * (t : ℝ)) := by
  let q := ywGapSensor σ S.path R.path n
  let ρ := boundedClosedExitTime q T
  let Z := fun s ω => S.path s ω - R.path s ω
  let U := fun s ω => |Z (min s (ρ ω)) ω|
  let E := fun s => ∫ ω, U s ω ∂P
  let A := (F.correction m : ℝ) * (T : ℝ) + (F.error m : ℝ)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hqa : StronglyAdapted ℱ q := ywGapSensor_adapted S R n
  have hqc : ∀ᵐ ω ∂P, Continuous (fun s => q s ω) := ywGapSensor_continuous S R n
  have hZa : StronglyAdapted ℱ Z := fun s => (S.adapted s).sub (R.adapted s)
  have hZc : ∀ᵐ ω ∂P, Continuous (fun s => Z s ω) := by
    filter_upwards [S.continuous_path, R.continuous_path] with ω hs hr
    exact hs.sub hr
  have hprefix := ywGapSensor_prefix_bounds S R h0 n T
  have hUm (s) : AEStronglyMeasurable (U s) P :=
    continuous_abs.comp_aestronglyMeasurable
      (closed_exit_stopped_scalar_aestronglyMeasurable q hqa hqc Z hZa hZc T s)
  have hUc : ∀ᵐ ω ∂P, Continuous (fun s => U s ω) :=
    hZc.mono fun _ hz => (hz.comp (continuous_id.min continuous_const)).abs
  have hUb : ∀ᵐ ω ∂P, ∀ s, ‖U s ω‖ ≤ ((n + 1 : ℝ≥0) : ℝ) := by
    filter_upwards [hprefix] with ω hp s
    rw [Real.norm_eq_abs, abs_abs]
    simpa only [Nat.cast_add, Nat.cast_one, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] using
      (hp (min s (ρ ω)) (min_le_right _ _)).1
  have hUi (s) : Integrable (U s) P :=
    (integrable_const ((n + 1 : ℝ≥0) : ℝ)).mono' (hUm s) (hUb.mono fun _ h => h s)
  have hEc : Continuous E := bounded_process_expectation_continuous U hUm hUc (n+1) hUb
  have htime (s) := bounded_process_time_expectation U hUm hUc (n+1) hUb s
  have hEn (s) : 0 ≤ E s := integral_nonneg fun _ => abs_nonneg _
  obtain ⟨J, hJspec, hpath⟩ := reflected_smooth_ito_bound S R F hSD hRD L hb m
  let W := fun s ω => deriv (F.test m) (Z s ω) * (σ (S.path s ω) - σ (R.path s ω))
  have hφc : Continuous (deriv (F.test m)) := by
    simpa only [iteratedDeriv_one] using (F.smooth m).continuous_iteratedDeriv 1 (by norm_num)
  have hWa : StronglyAdapted ℱ W := fun s =>
    (hφc.comp_stronglyMeasurable (hZa s)).mul ((S.noise_adapted s).sub (R.noise_adapted s))
  have hWc : ∀ᵐ ω ∂P, Continuous (fun s => W s ω) := by
    filter_upwards [hZc, S.noise_continuous, R.noise_continuous] with ω hz hs hr
    exact (hφc.comp hz).mul (hs.sub hr)
  have hWb (s : ℝ≥0) : ∀ᵐ ω ∂P, ∀ r ≤ min s (ρ ω), ‖W r ω‖ ≤ ((n+1 : ℝ≥0) : ℝ) := by
    filter_upwards [hprefix] with ω hp r hr
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hk := (hp r (hr.trans (min_le_right _ _))).2
    have hs := F.slope_bound m (Z r ω)
    calc
      _ ≤ 1 * (n+1 : ℝ) := mul_le_mul hs hk (abs_nonneg _) (by norm_num)
      _ = _ := by simp
  have hvol (s : ℝ≥0) (hs : s ≤ T) : E s ≤ A + (L : ℝ) * ∫ r in Ioc (0 : ℝ) (s : ℝ), E r.toNNReal := by
    have hmean := canonicalLocalItoSpec_closed_exit_prefix_mean hB ℱ hBa hind W hWa hWc J hJspec
      q hqa hqc T s hs (n+1) (hWb s)
    let V := fun ω => ∫ r in Ioc (0 : ℝ) (s : ℝ), U r.toNNReal ω
    have hVi : Integrable V P := (htime s).1
    have hpoint : ∀ᵐ ω ∂P, U s ω ≤ J (min s (ρ ω)) ω + (L : ℝ) * V ω + A := by
      filter_upwards [hpath, hZc, h0] with ω hp hz hz0
      let τ := min s (ρ ω)
      have hraw : (∫ r in Ioc (0 : ℝ) (τ : ℝ), |Z r.toNNReal ω|) ≤ V ω := by
        have hUpath : Continuous (fun r => U r ω) := (hz.comp (continuous_id.min continuous_const)).abs
        have hUinti (a : ℝ≥0) : IntegrableOn (fun r : ℝ => U r.toNNReal ω) (Ioc (0 : ℝ) (a : ℝ)) :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le a.coe_nonneg).mp
            ((hUpath.comp continuous_real_toNNReal).intervalIntegrable 0 a)
        calc
          _ = ∫ r in Ioc (0 : ℝ) (τ : ℝ), U r.toNNReal ω := by
            apply setIntegral_congr_fun measurableSet_Ioc
            intro r hr
            have hrρ : r.toNNReal ≤ ρ ω :=
              (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans (min_le_right _ _)
            simp only [U, min_eq_left hrρ]
          _ ≤ V ω := by
            apply setIntegral_mono_set (hUinti s)
            · exact Eventually.of_forall fun _ => abs_nonneg _
            · exact Eventually.of_forall fun r hr => ⟨hr.1, hr.2.trans (NNReal.coe_le_coe.mpr (min_le_left _ _))⟩
      have hzero : F.test m (S.path 0 ω - R.path 0 ω) = 0 := by rw [hz0, sub_self, F.zero m]
      have hτT : (τ : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr ((min_le_left _ _).trans hs)
      have hc := mul_le_mul_of_nonneg_left hτT (F.correction m).coe_nonneg
      have hd := mul_le_mul_of_nonneg_left hraw L.coe_nonneg
      have h := hp τ
      rw [hzero, sub_zero] at h
      have ha := (F.approximate m (S.path τ ω - R.path τ ω)).1
      change |Z τ ω| ≤ _
      dsimp only [A, Z] at *
      linarith only [h, ha, hd, hc]
    have hint := integral_mono_ae (hUi s)
      ((hmean.1.add (hVi.const_mul (L : ℝ))).add (integrable_const A)) hpoint
    have ho := integral_add (hmean.1.add (hVi.const_mul (L : ℝ))) (integrable_const A)
    have hi := integral_add hmean.1 (hVi.const_mul (L : ℝ))
    simp only [Pi.add_apply] at hint ho hi
    rw [ho, hi, integral_const_mul, hmean.2, (htime s).2, integral_const] at hint
    simp only [zero_add, probReal_univ, one_smul] at hint
    change E s ≤ _ at hint
    dsimp only [E] at *
    linarith only [hint]
  have hgr := continuous_volterra_le_exp (fun r : ℝ => E r.toNNReal)
    (hEc.comp continuous_real_toNNReal) A L T hA L.coe_nonneg
    (fun r _ => hEn r.toNNReal)
    (by
      intro r hr
      have h := hvol r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2)
      rw [Real.coe_toNNReal r hr.1] at h
      rw [intervalIntegral.integral_of_le hr.1]
      exact h) t ⟨t.coe_nonneg, ht⟩
  simpa only [Real.toNNReal_coe, E, U, Z, A, ρ, q] using hgr

/-- Integrability of the actual stopped gap follows from its derived prefix
bound, even when neither original solution has an integrable initial state. -/
theorem ywGapSensor_stopped_gap_integrable (S R : LocalSol)
    (h0 : S.path 0 =ᵐ[P] R.path 0) (n : ℕ) (T t : ℝ≥0) :
    Integrable (fun ω => |S.path (min t (boundedClosedExitTime (ywGapSensor σ S.path R.path n) T ω)) ω -
      R.path (min t (boundedClosedExitTime (ywGapSensor σ S.path R.path n) T ω)) ω|) P := by
  let q := ywGapSensor σ S.path R.path n
  let Z := fun s ω => S.path s ω - R.path s ω
  have hqa := ywGapSensor_adapted S R n
  have hqc := ywGapSensor_continuous S R n
  have hZa : StronglyAdapted ℱ Z := fun s => (S.adapted s).sub (R.adapted s)
  have hZc : ∀ᵐ ω ∂P, Continuous (fun s => Z s ω) := by
    filter_upwards [S.continuous_path, R.continuous_path] with ω hs hr
    exact hs.sub hr
  have hm := continuous_abs.comp_aestronglyMeasurable
    (closed_exit_stopped_scalar_aestronglyMeasurable q hqa hqc Z hZa hZc T t)
  apply (integrable_const ((n+1 : ℝ≥0) : ℝ)).mono' hm
  filter_upwards [ywGapSensor_prefix_bounds S R h0 n T] with ω hp
  rw [Real.norm_eq_abs, abs_abs]
  simpa only [NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, Nat.cast_add, Nat.cast_one] using
    (hp (min t (boundedClosedExitTime q T ω)) (min_le_right _ _)).1

/-- Every actual localizing prefix has zero gap; all smooth-test errors have
been sent to zero, not retained as assumptions. -/
theorem reflected_stopped_pathwise_equal (S R : LocalSol) {D₀ : Set ℝ}
    (F : YWTestFamilyOn σ D₀)
    (hSD : ∀ᵐ ω ∂P, ∀ t, S.path t ω ∈ D₀)
    (hRD : ∀ᵐ ω ∂P, ∀ t, R.path t ω ∈ D₀)
    (L : ℝ≥0) (hb : LipschitzOnWith L b D₀) (h0 : S.path 0 =ᵐ[P] R.path 0)
    (n : ℕ) (T t : ℝ≥0) (ht : t ≤ T) :
    (fun ω => S.path (min t (boundedClosedExitTime (ywGapSensor σ S.path R.path n) T ω)) ω) =ᵐ[P]
      (fun ω => R.path (min t (boundedClosedExitTime (ywGapSensor σ S.path R.path n) T ω)) ω) := by
  let U := fun ω => |S.path (min t (boundedClosedExitTime (ywGapSensor σ S.path R.path n) T ω)) ω -
    R.path (min t (boundedClosedExitTime (ywGapSensor σ S.path R.path n) T ω)) ω|
  have hlim : Tendsto (fun m => ((F.correction m : ℝ) * (T : ℝ) + (F.error m : ℝ)) *
      Real.exp ((L : ℝ) * (t : ℝ))) atTop (𝓝 0) := by
    simpa only [zero_mul, zero_add] using
      ((F.correction_tendsto.mul_const (T : ℝ)).add F.error_tendsto).mul_const
        (Real.exp ((L : ℝ) * (t : ℝ)))
  have hz : (∫ ω, U ω ∂P) = 0 := by
    apply le_antisymm _ (integral_nonneg fun _ => abs_nonneg _)
    exact ge_of_tendsto hlim (Eventually.of_forall fun m =>
      reflected_stopped_l1_bound S R F hSD hRD L hb h0 m n T t ht)
  have hi : Integrable U P := ywGapSensor_stopped_gap_integrable S R h0 n T t
  have hae := (integral_eq_zero_iff_of_nonneg (fun ω => abs_nonneg
    (S.path (min t (boundedClosedExitTime (ywGapSensor σ S.path R.path n) T ω)) ω -
      R.path (min t (boundedClosedExitTime (ywGapSensor σ S.path R.path n) T ω)) ω)) hi).mp hz
  exact hae.mono fun _ h => sub_eq_zero.mp (abs_eq_zero.mp h)

/-- Pathwise uniqueness for genuine unbounded reflected solutions with common
moving walls, Brownian driver and initial value. Localization is discharged;
the analytic test family is the only separate analytic input. Coefficients
outside the supplied state domain play no role. -/
theorem reflected_pathwise_unique (S R : LocalSol) {D₀ : Set ℝ}
    (F : YWTestFamilyOn σ D₀)
    (hSD : ∀ᵐ ω ∂P, ∀ t, S.path t ω ∈ D₀)
    (hRD : ∀ᵐ ω ∂P, ∀ t, R.path t ω ∈ D₀)
    (L : ℝ≥0) (hb : LipschitzOnWith L b D₀) (h0 : S.path 0 =ᵐ[P] R.path 0) :
    ∀ᵐ ω ∂P, ∀ T, S.path T ω = R.path T ω := by
  have heq (T : ℝ≥0) : S.path T =ᵐ[P] R.path T := by
    have hstopped (n : ℕ) := reflected_stopped_pathwise_equal S R F hSD hRD L hb h0 n T T le_rfl
    filter_upwards [ae_all_iff.mpr hstopped, ywGapSensor_eventually_no_exit S R T] with ω hs hno
    obtain ⟨n, hn⟩ := hno
    have h := hs n
    simpa only [hn, min_self] using h
  exact continuous_process_indistinguishable S.path R.path S.continuous_path R.continuous_path heq

end InterlacingDiffusions.Stochastic
