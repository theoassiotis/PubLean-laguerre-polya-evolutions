module

public import InterlacingDiffusions.Stochastic.CompactExitDynkinDiscountLimitGreen
public import InterlacingDiffusions.Analysis.ScalarDiffusionCompactEscape
import Mathlib.Tactic

/-! Actual fixed-compact exit clocks are strictly before the source interior
lifetime and retain the genuine common path trace through their physical exit. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- A genuine fixed-compact physical exit lies strictly before the global
interior lifetime, with actual same-basis path agreement through that clock. -/
theorem compact_exit_trace_before_interior_lifetime
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
    {hBa : StronglyAdapted ℱ B}
    {hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P}
    {a b : ℝ → ℝ} {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
    {l u x : ℝ} (hlx : l < x) (hxu : x < u) (hI : Icc l u ⊆ I)
    {E : ScalarInteriorExhaustion I x}
    (G : ScalarInteriorFamily P B hB ℱ hBa hind a b E)
    (F : ScalarCompactHorizonFamily P B hB ℱ hBa hind a b l u x) :
    ∀ᵐ ω ∂P, (F.exitNNReal ω : WithTop ℝ≥0) < G.lifetime ω ∧
      ∀ t ≤ F.exitNNReal ω, F.path t ω = G.path t ω := by
  obtain ⟨N,hN⟩ := E.eventually_contains_compact isCompact_Icc hI
  let m : ℕ → ℕ := fun n => max n N
  have hcontain (n) : Icc l u ⊆ Ioo (E.lower (m n)) (E.upper (m n)) := hN _ (le_max_right _ _)
  have hcmp (n) : ∀ᵐ ω ∂P, F.clock n ω ≤ G.clock (m n) ω ∧
      ∀ t ≤ F.clock n ω, (F.prefix_data n).path t ω = (G.prefix_data (m n)).path t ω :=
    ScalarStoppedPrefixSDE.nested_consistent_of_regular hB ℱ hBa hind R
      ((hcontain n ⟨le_rfl,(hlx.trans hxu).le⟩).1.le) hxu hlx
      ((hcontain n ⟨(hlx.trans hxu).le,le_rfl⟩).2.le) (E.inside (m n))
      (scalarInteriorHorizon_pos n) (scalarInteriorHorizon_pos (m n))
      (scalarInteriorHorizon_monotone (le_max_left _ _))
      (F.prefix_data n) (G.prefix_data (m n)) (F.noise_cap n) (G.noise_cap (m n))
      (F.noise_bound n) (G.noise_bound (m n))
  have hxI : x ∈ I := hI ⟨hlx.le,hxu.le⟩
  filter_upwards [ae_all_iff.mpr hcmp,F.eventually_clock_eq_exitNNReal R hlx hxu hxI
    (by norm_num : (0 : ℝ) < 1) (hI ⟨le_rfl,(hlx.trans hxu).le⟩)
    (hI ⟨(hlx.trans hxu).le,le_rfl⟩),F.path_original_prefix R hlx hxu hI,G.path_prefix]
    with ω hc he hF hG
  obtain ⟨K,hK⟩ := scalarInteriorHorizon_covers (F.exitNNReal ω)
  obtain ⟨n,hn,hnK⟩ := (he.and (eventually_ge_atTop K)).exists
  have htcap : F.exitNNReal ω < scalarInteriorHorizon n :=
    hK.trans_le (scalarInteriorHorizon_monotone hnK)
  have horder : F.exitNNReal ω ≤ G.clock (m n) ω := by rw [← hn]; exact (hc n).1
  have htrace (t) (ht : t ≤ F.exitNNReal ω) : F.path t ω = G.path t ω := by
    have htn : t ≤ F.clock n ω := by rwa [hn]
    exact (hF n t htn).symm.trans (((hc n).2 t htn).trans (hG (m n) t (ht.trans horder)).symm)
  have hstrict : F.exitNNReal ω < G.clock (m n) ω := by
    by_contra hnot
    have heq : G.clock (m n) ω = F.exitNNReal ω := le_antisymm (le_of_not_gt hnot) horder
    have hclockcap : G.clock (m n) ω < scalarInteriorHorizon (m n) :=
      heq ▸ htcap.trans_le (scalarInteriorHorizon_monotone (le_max_left _ _))
    have htouch := boundedClosedExitTime_touch (scalarInteriorSensor (G.prefix_data (m n)).path
      (E.lower (m n)) (E.upper (m n))) (scalarInteriorHorizon (m n)) ω
      (scalarInteriorSensor_continuous _ _ _ ω ((G.prefix_data (m n)).continuous_path ω)) hclockcap
    have hterminal := (F.prefix_data n).prefix_bounds (scalarInteriorHorizon_pos n) hlx hxu ω le_rfl
    have hmatched := (hc n).2 (F.clock n ω) le_rfl
    have hinside := hcontain n hterminal
    change (F.prefix_data n).path (F.clock n ω) ω ∈ Ioo (E.lower (m n)) (E.upper (m n)) at hinside
    rw [hmatched,hn,← heq] at hinside
    change min ((G.prefix_data (m n)).path (G.clock (m n) ω) ω-E.lower (m n))
      (E.upper (m n)-(G.prefix_data (m n)).path (G.clock (m n) ω) ω) ≤ 0 at htouch
    exact (not_le_of_gt (lt_min (sub_pos.mpr hinside.1) (sub_pos.mpr hinside.2))) htouch
  exact ⟨(WithTop.coe_lt_coe.mpr hstrict).trans_le
    (le_iSup (fun k => (G.clock k ω : WithTop ℝ≥0)) (m n)),htrace⟩

end InterlacingDiffusions.Stochastic
