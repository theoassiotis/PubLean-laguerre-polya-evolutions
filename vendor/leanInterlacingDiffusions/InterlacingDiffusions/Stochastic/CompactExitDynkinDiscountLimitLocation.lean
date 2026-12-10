module

public import InterlacingDiffusions.Stochastic.CompactExitDynkinDiscountLimitExit
import Mathlib.Tactic

/-! Actual physical compact exit-location laws from the source scale
harmonic function and genuine capped stochastic Dynkin identities. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.ScalarCompactHorizonFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {l u x : ℝ}
  (F : ScalarCompactHorizonFamily P B hB ℱ hBa hind a b l u x)

/-- Actual capped terminal states eventually equal the true finite exit
state, on one common event. -/
theorem eventually_terminal_eq_exitLocation
    {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I) (hlx : l < x) (hxu : x < u)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k) (hl : l ∈ I) (hu : u ∈ I) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      (F.prefix_data n).path (F.clock n ω) ω = F.exitLocation ω := by
  filter_upwards [F.eventually_clock_eq_exitNNReal R hlx hxu hc hk hl hu,
    F.path_original_prefix R hlx hxu (R.ordConnected.out hl hu)] with ω he hp
  filter_upwards [he] with n hn
  rw [hp n _ le_rfl,hn]
  rfl

/-- A source-local C² harmonic test has its actual exit expectation. This
is derived from the proved capped Dynkin theorem and bounded convergence. -/
theorem exit_harmonic_mean
    {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I) (hlx : l < x) (hxu : x < u)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k) (hl : l ∈ I) (hu : u ∈ I)
    (v : ℝ → ℝ) (hv : ContDiffOn ℝ 2 v I)
    (hLv : ∀ z ∈ Icc l u, scalarDiffusionGenerator a b v z = 0) :
    Integrable (fun ω => v (F.exitLocation ω)) P ∧
      (∫ ω, v (F.exitLocation ω) ∂P) = v x := by
  have hs : Icc l u ⊆ I := R.ordConnected.out hl hu
  have hd (n) := (F.prefix_data n).exit_dynkin_local (F.noise_cap n) (F.noise_bound n)
    (scalarInteriorHorizon_pos n) hlx hxu (fun z hz => (R.positive z (hs hz)).le)
    R.isOpen v hv hs
  have he (n) : (∫ ω, v ((F.prefix_data n).path (F.clock n ω) ω) ∂P) = v x := by
    have hz (ω : Ω) : (∫ r in Ioc (0 : ℝ) (F.clock n ω : ℝ),
        scalarDiffusionGenerator a b v ((F.prefix_data n).path r.toNNReal ω)) = 0 := by
      calc
        _ = ∫ r in Ioc (0 : ℝ) (F.clock n ω : ℝ), (0 : ℝ) := by
          apply setIntegral_congr_fun measurableSet_Ioc
          intro r hr
          exact hLv _ ((F.prefix_data n).prefix_bounds (scalarInteriorHorizon_pos n) hlx hxu ω
            (Real.toNNReal_le_iff_le_coe.mpr hr.2))
        _ = 0 := by simp
    have hh := (hd n).2.2
    change (∫ ω, v ((F.prefix_data n).path (F.clock n ω) ω) ∂P)-v x =
      ∫ ω, (∫ r in Ioc (0 : ℝ) (F.clock n ω : ℝ),
        scalarDiffusionGenerator a b v ((F.prefix_data n).path r.toNNReal ω)) ∂P at hh
    simp only [hz,MeasureTheory.integral_zero] at hh
    exact sub_eq_zero.mp hh
  obtain ⟨D,hD⟩ := (isCompact_Icc : IsCompact (Icc l u)).exists_bound_of_continuousOn (hv.continuousOn.mono hs)
  have hbound (n) : ∀ᵐ ω ∂P, ‖v ((F.prefix_data n).path (F.clock n ω) ω)‖ ≤ D :=
    Eventually.of_forall fun ω => hD _ ((F.prefix_data n).prefix_bounds
      (scalarInteriorHorizon_pos n) hlx hxu ω le_rfl)
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => v ((F.prefix_data n).path (F.clock n ω) ω)) atTop
      (𝓝 (v (F.exitLocation ω))) := by
    filter_upwards [F.eventually_terminal_eq_exitLocation R hlx hxu hc hk hl hu] with ω he
    apply tendsto_const_nhds.congr'
    exact he.mono fun _ hn => (congrArg v hn).symm
  have hm := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hd n).1.aestronglyMeasurable) hlim
  have hexit : ∀ᵐ ω ∂P, ‖v (F.exitLocation ω)‖ ≤ D := by
    filter_upwards [F.exitLocation_endpoints R hlx hxu hc hk hl hu] with ω hω
    rcases hω with hL | hU
    · rw [hL]; exact hD l ⟨le_rfl,(hlx.trans hxu).le⟩
    · rw [hU]; exact hD u ⟨(hlx.trans hxu).le,le_rfl⟩
  have ht := tendsto_integral_of_dominated_convergence (fun _ => D)
    (fun n => (hd n).1.aestronglyMeasurable) (integrable_const D) hbound hlim
  have hconst : Tendsto (fun n => ∫ ω, v ((F.prefix_data n).path (F.clock n ω) ω) ∂P) atTop (𝓝 (v x)) := by
    simpa only [he] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => v x) atTop (𝓝 (v x)))
  exact ⟨(integrable_const D).mono' hm hexit,tendsto_nhds_unique ht hconst⟩

/-- The source scale primitive satisfies its genuine physical-exit mean. -/
theorem exit_scale_mean
    {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I) (hlx : l < x) (hxu : x < u)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k) (hl : l ∈ I) (hu : u ∈ I) :
    Integrable (fun ω => scalarScalePrimitive a b c k (F.exitLocation ω)) P ∧
      (∫ ω, scalarScalePrimitive a b c k (F.exitLocation ω) ∂P) = scalarScalePrimitive a b c k x := by
  exact F.exit_harmonic_mean R hlx hxu hc hk hl hu (scalarScalePrimitive a b c k)
    (R.scalePrimitive_contDiffOn hc k) (fun z hz => R.scalePrimitive_generator_zero hc
      (R.ordConnected.out hl hu hz))

/-- The actual two-endpoint exit probabilities are the source scale ratios.
These are compact interior endpoints, with no ambient endpoint classification. -/
theorem exit_endpoint_probabilities
    {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I) (hlx : l < x) (hxu : x < u)
    {c k : ℝ} (hc : c ∈ I) (hk : 0 < k) (hl : l ∈ I) (hu : u ∈ I) :
    P.real {ω | F.exitLocation ω = u} =
      (scalarScalePrimitive a b c k x-scalarScalePrimitive a b c k l) /
        (scalarScalePrimitive a b c k u-scalarScalePrimitive a b c k l) ∧
    P.real {ω | F.exitLocation ω = l} =
      (scalarScalePrimitive a b c k u-scalarScalePrimitive a b c k x) /
        (scalarScalePrimitive a b c k u-scalarScalePrimitive a b c k l) := by
  let s := scalarScalePrimitive a b c k
  have hm := F.exit_scale_mean R hlx hxu hc hk hl hu
  have hlt : s l < s u := R.scalePrimitive_strictMonoOn hc hk hl hu (hlx.trans hxu)
  have hden : s u-s l ≠ 0 := (sub_pos.mpr hlt).ne'
  have hend := F.exitLocation_endpoints R hlx hxu hc hk hl hu
  have hn (y : ℝ) (hy : y ∈ I) : NullMeasurableSet {ω | F.exitLocation ω = y} P := by
    have hh : NullMeasurableSet {ω | s (F.exitLocation ω) = s y} P :=
      hm.1.aemeasurable.nullMeasurableSet_preimage (measurableSet_singleton (s y))
    apply hh.congr
    filter_upwards [hend] with ω hω
    change (s (F.exitLocation ω) = s y) = (F.exitLocation ω = y)
    apply propext
    exact (R.scalePrimitive_strictMonoOn hc hk).injOn.eq_iff
      (hω.elim (fun h => h.symm ▸ hl) (fun h => h.symm ▸ hu)) hy
  have hU : (fun ω => (s (F.exitLocation ω)-s l)/(s u-s l)) =ᵐ[P]
      {ω | F.exitLocation ω = u}.indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [hend] with ω hω
    rw [Set.indicator_apply]
    rcases hω with hL | hU
    · simp only [mem_ofPred_eq,hL,ite_eq_right (ne_of_lt (hlx.trans hxu)),sub_self,zero_div]
    · simp only [mem_ofPred_eq,hU,ite_true,div_self hden]
  have hL : (fun ω => (s u-s (F.exitLocation ω))/(s u-s l)) =ᵐ[P]
      {ω | F.exitLocation ω = l}.indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [hend] with ω hω
    rw [Set.indicator_apply]
    rcases hω with hL | hU
    · simp only [mem_ofPred_eq,hL,ite_true,div_self hden]
    · simp only [mem_ofPred_eq,hU,ite_eq_right (ne_of_gt (hlx.trans hxu)),sub_self,zero_div]
  constructor
  · calc
      P.real {ω | F.exitLocation ω = u} =
          ∫ ω, {ω | F.exitLocation ω = u}.indicator (fun _ => (1 : ℝ)) ω ∂P := by
        rw [integral_indicator₀ (hn u hu),setIntegral_const]
        simp [s]
      _ = ∫ ω, (s (F.exitLocation ω)-s l)/(s u-s l) ∂P := (integral_congr_ae hU).symm
      _ = (s x-s l)/(s u-s l) := by
        rw [integral_div,integral_sub hm.1 (integrable_const (s l)),hm.2]
        simp [s]
  · calc
      P.real {ω | F.exitLocation ω = l} =
          ∫ ω, {ω | F.exitLocation ω = l}.indicator (fun _ => (1 : ℝ)) ω ∂P := by
        rw [integral_indicator₀ (hn l hl),setIntegral_const]
        simp [s]
      _ = ∫ ω, (s u-s (F.exitLocation ω))/(s u-s l) ∂P := (integral_congr_ae hL).symm
      _ = (s u-s x)/(s u-s l) := by
        rw [integral_div,integral_sub (integrable_const (s u)) hm.1,hm.2]
        simp [s]

end InterlacingDiffusions.Stochastic.ScalarCompactHorizonFamily
