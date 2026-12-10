module

public import InterlacingDiffusions.Stochastic.CompactExitScaleLyapunovMean
import Mathlib.Tactic

/-! Genuine infinite-scale physical endpoint nonarrival, without an
entire-past opposite-level restriction. No finite-scale criterion is inferred. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic.ScalarInteriorFamily
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {x : ℝ} {E : ScalarInteriorExhaustion I x}
  (F : ScalarInteriorFamily P B hB ℱ hBa hind a b E)

/-- A genuinely nonnegative local C² Lyapunov function with bounded generator
rules out finite-lifetime cutoff arrivals along any divergent test-state tail. -/
theorem cutoff_arrival_measure_zero_of_lyapunov
    (R : ScalarDiffusionRegularOn a b I) (g : ℝ → ℝ) (hg : ContDiffOn ℝ 2 g I)
    (hpos : ∀ z ∈ I, 0 ≤ g z) (C : ℝ≥0)
    (hC : ∀ z ∈ I, ‖scalarDiffusionGenerator a b g z‖ ≤ (C : ℝ))
    (d : ℕ → ℝ) (hdiv : Tendsto (fun n => g (d n)) atTop atTop) :
    P {ω | ∃ L : ℝ≥0, F.lifetime ω=(L : WithTop ℝ≥0) ∧
      ∀ᶠ n : ℕ in atTop, F.path (F.clock n ω) ω=d n} = 0 := by
  have hnot := ae_all_iff.mpr (fun N => F.lyapunovStoppedTest_not_diverge R g hg hpos C hC (scalarInteriorHorizon N))
  have hh : ∀ᵐ ω ∂P, ¬(∃ L : ℝ≥0, F.lifetime ω=(L : WithTop ℝ≥0) ∧
      ∀ᶠ n : ℕ in atTop, F.path (F.clock n ω) ω=d n) := by
    filter_upwards [hnot,F.path_prefix] with ω hn hp hω
    obtain ⟨L,hL,harrival⟩ := hω
    obtain ⟨N,hN⟩ := scalarInteriorHorizon_covers L
    apply hn N
    apply hdiv.congr'
    filter_upwards [harrival] with n he
    have htL : F.clock n ω ≤ L := WithTop.coe_le_coe.mp
      ((le_iSup (fun k => (F.clock k ω : WithTop ℝ≥0)) n).trans_eq hL)
    have hcap := boundedClosedExitTime_le (scalarInteriorSensor (F.prefix_data n).path (E.lower n) (E.upper n))
      (scalarInteriorHorizon n) ω
    have hm : F.clock n ω ≤ min (scalarInteriorHorizon N) (scalarInteriorHorizon n) :=
      le_min (htL.trans hN.le) hcap
    change g (d n) = g ((F.prefix_data n).path (min (min (scalarInteriorHorizon N) (scalarInteriorHorizon n)) (F.clock n ω)) ω)
    rw [min_eq_right hm,← hp n _ le_rfl,he]
  simpa only [ae_iff,not_not] using hh

/-- Negative infinite scale yields an actual nonnegative lower Lyapunov
whose values on the lower exhaustion tend to infinity. -/
theorem lowerScaleLyapunov_exhaustion_tendsto
    (R : ScalarDiffusionRegularOn a b I) {c k p q : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (hp : p ∈ I) (hq : q ∈ I) (hpq : p < q)
    (hscale : Tendsto (fun n => scalarScalePrimitive a b c k (E.lower n)) atTop atBot) :
    Tendsto (fun n => scalarLowerScaleLyapunov a b c k p q (E.lower n)) atTop atTop := by
  obtain ⟨N,hN⟩ := E.covers p hp
  have htail : ∀ᶠ n : ℕ in atTop, scalarScalePrimitive a b c k p-
      scalarScalePrimitive a b c k (E.lower n) ≤ scalarLowerScaleLyapunov a b c k p q (E.lower n) := by
    filter_upwards [eventually_ge_atTop N] with n hn
    exact R.lowerScaleLyapunov_tail hc hp hq
      (E.inside n ⟨le_rfl,((E.lower_initial n).trans (E.upper_initial n)).le⟩) hk hpq
      ((E.lower_antitone hn).trans hN.1.le)
  apply tendsto_atTop_mono' atTop htail
  simpa only [sub_eq_add_neg,Function.comp_apply] using tendsto_atTop_add_const_left atTop
    (scalarScalePrimitive a b c k p) (tendsto_neg_atBot_atTop.comp hscale)

/-- Positive infinite scale gives the analogous upper exhaustion divergence. -/
theorem upperScaleLyapunov_exhaustion_tendsto
    (R : ScalarDiffusionRegularOn a b I) {c k p q : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (hp : p ∈ I) (hq : q ∈ I) (hpq : p < q)
    (hscale : Tendsto (fun n => scalarScalePrimitive a b c k (E.upper n)) atTop atTop) :
    Tendsto (fun n => scalarUpperScaleLyapunov a b c k p q (E.upper n)) atTop atTop := by
  obtain ⟨N,hN⟩ := E.covers q hq
  have htail : ∀ᶠ n : ℕ in atTop, scalarScalePrimitive a b c k (E.upper n)-
      scalarScalePrimitive a b c k q ≤ scalarUpperScaleLyapunov a b c k p q (E.upper n) := by
    filter_upwards [eventually_ge_atTop N] with n hn
    exact R.upperScaleLyapunov_tail hc hp hq
      (E.inside n ⟨((E.lower_initial n).trans (E.upper_initial n)).le,le_rfl⟩) hk hpq
      (hN.2.le.trans (E.upper_monotone hn))
  apply tendsto_atTop_mono' atTop htail
  simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop
    (-scalarScalePrimitive a b c k q) hscale

/-- The actual finite-lifetime endpoint trace on the lower side forces
actual late spatial cutoffs to use the lower compact boundary. -/
theorem lower_endpoint_ae_subset_cutoff_arrival
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (R : ScalarDiffusionRegularOn a b I) :
    {ω | ∃ L : ℝ≥0, F.lifetime ω=(L : WithTop ℝ≥0) ∧ F.endpoint ω < (x : EReal)} ≤ᵐ[P]
      {ω | ∃ L : ℝ≥0, F.lifetime ω=(L : WithTop ℝ≥0) ∧
        ∀ᶠ n : ℕ in atTop, F.path (F.clock n ω) ω=E.lower n} := by
  filter_upwards [F.finite_lifetime_tendsto_endpoint hnull R,F.clock_tendsto_finite_lifetime,
    F.finite_lifetime_spatial_exit] with ω ht hc he hω
  obtain ⟨L,hL,hs⟩ := hω
  have hlim := (ht L hL).comp (hc L hL)
  have hbelow := hlim.eventually (isOpen_Iio.mem_nhds hs)
  obtain ⟨N,hN⟩ := scalarInteriorHorizon_covers L
  refine ⟨L,hL,?_⟩
  filter_upwards [hbelow,eventually_ge_atTop N] with n hn hnN
  have hsp := he L hL n (hN.trans_le (scalarInteriorHorizon_monotone hnN))
  rcases hsp with hleft | hright
  · exact hleft
  · have hr : F.path (F.clock n ω) ω < x := EReal.coe_lt_coe_iff.mp hn
    rw [hright] at hr
    exact False.elim ((not_lt_of_ge (E.upper_initial n).le) hr)

/-- Symmetric upper endpoint-to-actual-cutoff event inclusion. -/
theorem upper_endpoint_ae_subset_cutoff_arrival
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (R : ScalarDiffusionRegularOn a b I) :
    {ω | ∃ L : ℝ≥0, F.lifetime ω=(L : WithTop ℝ≥0) ∧ (x : EReal) < F.endpoint ω} ≤ᵐ[P]
      {ω | ∃ L : ℝ≥0, F.lifetime ω=(L : WithTop ℝ≥0) ∧
        ∀ᶠ n : ℕ in atTop, F.path (F.clock n ω) ω=E.upper n} := by
  filter_upwards [F.finite_lifetime_tendsto_endpoint hnull R,F.clock_tendsto_finite_lifetime,
    F.finite_lifetime_spatial_exit] with ω ht hc he hω
  obtain ⟨L,hL,hs⟩ := hω
  have hlim := (ht L hL).comp (hc L hL)
  have habove := hlim.eventually (isOpen_Ioi.mem_nhds hs)
  obtain ⟨N,hN⟩ := scalarInteriorHorizon_covers L
  refine ⟨L,hL,?_⟩
  filter_upwards [habove,eventually_ge_atTop N] with n hn hnN
  rcases he L hL n (hN.trans_le (scalarInteriorHorizon_monotone hnN)) with hleft | hright
  · have hr : x < F.path (F.clock n ω) ω := EReal.coe_lt_coe_iff.mp hn
    rw [hleft] at hr
    exact False.elim ((not_lt_of_ge (E.lower_initial n).le) hr)
  · exact hright

/-- Genuine lower physical endpoint arrival has probability zero at negative
infinite scale, even when the path crossed other interior levels earlier. -/
theorem lower_endpoint_measure_zero_of_infinite_scale
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (R : ScalarDiffusionRegularOn a b I) {c k : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (hscale : Tendsto (fun n => scalarScalePrimitive a b c k (E.lower n)) atTop atBot) :
    P {ω | ∃ L : ℝ≥0, F.lifetime ω=(L : WithTop ℝ≥0) ∧ F.endpoint ω < (x : EReal)} = 0 := by
  have hx : x ∈ I := E.inside 0 ⟨(E.lower_initial 0).le,(E.upper_initial 0).le⟩
  obtain ⟨p,q,hpx,hxq,hpqI⟩ := scalar_open_interval_margin R.isOpen hx
  have hpq := hpx.trans hxq
  have hp := hpqI ⟨le_rfl,hpq.le⟩
  have hq := hpqI ⟨hpq.le,le_rfl⟩
  obtain ⟨C,hC⟩ := R.scaleLyapunov_generator_bounded hc hpq hp hq k
  have hz := F.cutoff_arrival_measure_zero_of_lyapunov R _
    (R.scaleLyapunov_contDiffOn hc hp hq k).1
    (fun z _ => (scalarScaleLyapunov_nonneg (a := a) (b := b) (c := c) hk hpq z).1)
    C (fun z hz => (hC z hz).1) E.lower
    (lowerScaleLyapunov_exhaustion_tendsto (E := E) R hc hk hp hq hpq hscale)
  exact le_antisymm ((measure_mono_ae (F.lower_endpoint_ae_subset_cutoff_arrival hnull R)).trans_eq hz) bot_le

/-- Genuine upper physical endpoint arrival is likewise excluded at positive
infinite scale. No finite-scale Feller criterion is asserted. -/
theorem upper_endpoint_measure_zero_of_infinite_scale
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (R : ScalarDiffusionRegularOn a b I) {c k : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (hscale : Tendsto (fun n => scalarScalePrimitive a b c k (E.upper n)) atTop atTop) :
    P {ω | ∃ L : ℝ≥0, F.lifetime ω=(L : WithTop ℝ≥0) ∧ (x : EReal) < F.endpoint ω} = 0 := by
  have hx : x ∈ I := E.inside 0 ⟨(E.lower_initial 0).le,(E.upper_initial 0).le⟩
  obtain ⟨p,q,hpx,hxq,hpqI⟩ := scalar_open_interval_margin R.isOpen hx
  have hpq := hpx.trans hxq
  have hp := hpqI ⟨le_rfl,hpq.le⟩
  have hq := hpqI ⟨hpq.le,le_rfl⟩
  obtain ⟨C,hC⟩ := R.scaleLyapunov_generator_bounded hc hpq hp hq k
  have hz := F.cutoff_arrival_measure_zero_of_lyapunov R _
    (R.scaleLyapunov_contDiffOn hc hp hq k).2
    (fun z _ => (scalarScaleLyapunov_nonneg (a := a) (b := b) (c := c) hk hpq z).2)
    C (fun z hz => (hC z hz).2) E.upper
    (upperScaleLyapunov_exhaustion_tendsto (E := E) R hc hk hp hq hpq hscale)
  exact le_antisymm ((measure_mono_ae (F.upper_endpoint_ae_subset_cutoff_arrival hnull R)).trans_eq hz) bot_le

/-- If scale is infinite at both physical ends, the actual constructed
interior lifetime is infinite almost surely. This is only the infinite-scale
nonarrival implication, not a finite-scale boundary criterion. -/
theorem lifetime_eq_top_ae_of_both_infinite_scales
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N=0 → MeasurableSet[ℱ 0] N)
    (R : ScalarDiffusionRegularOn a b I) {c k : ℝ} (hc : c ∈ I) (hk : 0 < k)
    (hLower : Tendsto (fun n => scalarScalePrimitive a b c k (E.lower n)) atTop atBot)
    (hUpper : Tendsto (fun n => scalarScalePrimitive a b c k (E.upper n)) atTop atTop) :
    ∀ᵐ ω ∂P, F.lifetime ω=⊤ := by
  have hL : ∀ᵐ ω ∂P, ¬(∃ L : ℝ≥0, F.lifetime ω=(L : WithTop ℝ≥0) ∧ F.endpoint ω<(x : EReal)) := by
    simpa only [ae_iff,not_not] using F.lower_endpoint_measure_zero_of_infinite_scale hnull R hc hk hLower
  have hU : ∀ᵐ ω ∂P, ¬(∃ L : ℝ≥0, F.lifetime ω=(L : WithTop ℝ≥0) ∧ (x : EReal)<F.endpoint ω) := by
    simpa only [ae_iff,not_not] using F.upper_endpoint_measure_zero_of_infinite_scale hnull R hc hk hUpper
  filter_upwards [hL,hU,F.finite_lifetime_endpoint_boundary hnull R] with ω hl hu hb
  by_contra hn
  obtain ⟨L,hL⟩ := WithTop.ne_top_iff_exists.mp hn
  have hx : x ∈ I := E.inside 0 ⟨(E.lower_initial 0).le,(E.upper_initial 0).le⟩
  have hne : F.endpoint ω≠(x : EReal) := fun h => (hb L hL.symm).2 ⟨x,hx,h.symm⟩
  rcases lt_or_gt_of_ne hne with hleft | hright
  · exact hl ⟨L,hL.symm,hleft⟩
  · exact hu ⟨L,hL.symm,hright⟩

end InterlacingDiffusions.Stochastic.ScalarInteriorFamily
