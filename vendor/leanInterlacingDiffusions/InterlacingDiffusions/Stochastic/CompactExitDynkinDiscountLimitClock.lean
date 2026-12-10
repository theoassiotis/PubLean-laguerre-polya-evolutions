module

public import InterlacingDiffusions.Stochastic.CompactExitDynkinDiscountLimitData
import Mathlib.Tactic

/-! The common stopped compact process has its genuine uncapped physical
exit. Finite physical clocks stabilize exactly; no finite-exit premise occurs. -/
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

/-- Literal uncapped first loss of the physical open compact interval. -/
def physicalExitTime (ω : Ω) : WithTop ℝ≥0 :=
  sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' {t | scalarInteriorSensor F.path l u t ω ≤ 0})

theorem clock_isStoppingTime (n : ℕ) : IsStoppingTime ℱ (fun ω => (F.clock n ω : WithTop ℝ≥0)) :=
  (F.prefix_data n).exit_isStoppingTime

theorem exitTime_isStoppingTime : IsStoppingTime ℱ F.exitTime := by
  intro t
  change MeasurableSet[ℱ t] {ω | (⨆ n, (F.clock n ω : WithTop ℝ≥0)) ≤ (t : WithTop ℝ≥0)}
  simpa only [iSup_le_iff,ofPred_forall] using MeasurableSet.iInter (fun n => F.clock_isStoppingTime n t)

variable {I : Set ℝ} (R : ScalarDiffusionRegularOn a b I)
  (hlx : l < x) (hxu : x < u) (hI : Icc l u ⊆ I)

include R hlx hxu hI in
theorem clock_monotone : ∀ᵐ ω ∂P, Monotone (fun n => F.clock n ω) := by
  have hc (n m : ℕ) : ∀ᵐ ω ∂P, n ≤ m → F.clock n ω ≤ F.clock m ω := by
    by_cases hnm : n ≤ m
    · exact (F.nested_consistency R hlx hxu hI n m hnm).mono fun ω h _ => h.1
    · exact Eventually.of_forall fun _ h => False.elim (hnm h)
  filter_upwards [ae_all_iff.mpr fun n => ae_all_iff.mpr (hc n)] with ω hh
  exact hh

include R hlx hxu hI in
theorem path_original_prefix : ∀ᵐ ω ∂P, ∀ n t, t ≤ F.clock n ω →
    (F.prefix_data n).path t ω = F.path t ω := by
  filter_upwards [F.path_prefix R hlx hxu hI] with ω hp n t ht
  have hh := hp n t (ht.trans (boundedClosedExitTime_le (scalarInteriorSensor (F.prefix_data n).path l u) _ ω))
  simpa only [stoppedPath,min_eq_left ht] using hh

include R hlx hxu hI in
theorem clock_eq_common_path_exit : ∀ᵐ ω ∂P, ∀ n,
    F.clock n ω = scalarInteriorExit F.path l u (scalarInteriorHorizon n) ω := by
  filter_upwards [F.path_original_prefix R hlx hxu hI,F.path_continuous R hlx hxu hI] with ω hp hc n
  apply boundedClosedExitTime_eq_of_prefix _ _ (scalarInteriorHorizon n) ω
    (scalarInteriorSensor_continuous _ l u ω ((F.prefix_data n).continuous_path ω))
    (scalarInteriorSensor_continuous _ l u ω hc)
  intro t ht
  change (min ((F.prefix_data n).path t ω-l) (u-(F.prefix_data n).path t ω) ≤ 0 ↔
    min (F.path t ω-l) (u-F.path t ω) ≤ 0)
  rw [hp n t ht]

include R hlx hxu hI in
theorem before_exit_positive : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
    (t : WithTop ℝ≥0) < F.exitTime ω → 0 < scalarInteriorSensor F.path l u t ω := by
  filter_upwards [F.path_original_prefix R hlx hxu hI] with ω hp t ht
  obtain ⟨n,hn⟩ := lt_iSup_iff.mp ht
  have hnt : t < F.clock n ω := WithTop.coe_lt_coe.mp hn
  have hh := boundedClosedExitTime_before (scalarInteriorSensor (F.prefix_data n).path l u)
    (scalarInteriorHorizon n) ω t hnt
  simpa only [scalarInteriorSensor,hp n t hnt.le] using hh

/-- Every finite capped clock lies before the literal uncapped physical exit. -/
private theorem common_clock_le_physical (ω : Ω) (n : ℕ)
    (heq : F.clock n ω = scalarInteriorExit F.path l u (scalarInteriorHorizon n) ω) :
    (F.clock n ω : WithTop ℝ≥0) ≤ F.physicalExitTime ω := by
  apply le_sInf
  rintro r ⟨t,ht,rfl⟩
  apply WithTop.coe_le_coe.mpr
  rw [heq]
  by_cases htn : t ≤ scalarInteriorHorizon n
  · exact csInf_le ⟨0,fun _ _ => bot_le⟩ (Or.inl ⟨htn,ht⟩)
  · exact (boundedClosedExitTime_le (scalarInteriorSensor F.path l u) _ ω).trans (le_of_not_ge htn)

include R hlx hxu hI in
/-- The supremum of actual capped clocks is the true physical compact exit
of the common stopped process, including the possible infinite-exit case. -/
theorem exitTime_eq_physical : ∀ᵐ ω ∂P, F.exitTime ω = F.physicalExitTime ω := by
  filter_upwards [F.clock_eq_common_path_exit R hlx hxu hI,F.path_continuous R hlx hxu hI] with ω he hc
  apply le_antisymm
  · exact iSup_le fun n => F.common_clock_le_physical ω n (he n)
  · by_cases htop : F.exitTime ω = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp htop
      obtain ⟨n,hn⟩ := scalarInteriorHorizon_covers s
      have hns : F.clock n ω ≤ s := WithTop.coe_le_coe.mp
        ((le_iSup (fun m => (F.clock m ω : WithTop ℝ≥0)) n).trans_eq hs.symm)
      have ht := boundedClosedExitTime_touch (scalarInteriorSensor F.path l u) (scalarInteriorHorizon n) ω
        (scalarInteriorSensor_continuous _ l u ω hc) (by change scalarInteriorExit F.path l u (scalarInteriorHorizon n) ω < _; rw [← he n]; exact hns.trans_lt hn)
      have hh : F.physicalExitTime ω ≤ (F.clock n ω : WithTop ℝ≥0) := sInf_le ⟨F.clock n ω,by change scalarInteriorSensor F.path l u (scalarInteriorExit F.path l u (scalarInteriorHorizon n) ω) ω ≤ 0 at ht; rwa [← he n] at ht,rfl⟩
      exact hh.trans (le_iSup (fun m => (F.clock m ω : WithTop ℝ≥0)) n)

include R hlx hxu hI in
/-- A finite genuine physical exit is attained by every sufficiently late
capped clock. This is derived from actual touch, not assumed as a limit. -/
theorem finite_exit_eventually_clock : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
    F.exitTime ω = (s : WithTop ℝ≥0) → ∀ᶠ n : ℕ in atTop, F.clock n ω = s := by
  filter_upwards [F.clock_eq_common_path_exit R hlx hxu hI,F.path_continuous R hlx hxu hI,
    F.exitTime_eq_physical R hlx hxu hI] with ω he hc hphys s hs
  obtain ⟨N,hN⟩ := scalarInteriorHorizon_covers s
  apply eventually_atTop.mpr
  refine ⟨N,?_⟩
  intro n hn
  have hsn : s < scalarInteriorHorizon n := hN.trans_le (scalarInteriorHorizon_monotone hn)
  have hns : F.clock n ω ≤ s := WithTop.coe_le_coe.mp
    ((le_iSup (fun m => (F.clock m ω : WithTop ℝ≥0)) n).trans_eq hs)
  have ht := boundedClosedExitTime_touch (scalarInteriorSensor F.path l u) (scalarInteriorHorizon n) ω
    (scalarInteriorSensor_continuous _ l u ω hc) (by change scalarInteriorExit F.path l u (scalarInteriorHorizon n) ω < _; rw [← he n]; exact hns.trans_lt hsn)
  have hraw : F.physicalExitTime ω ≤ (F.clock n ω : WithTop ℝ≥0) :=
    sInf_le ⟨F.clock n ω,by change scalarInteriorSensor F.path l u (scalarInteriorExit F.path l u (scalarInteriorHorizon n) ω) ω ≤ 0 at ht; rwa [← he n] at ht,rfl⟩
  apply le_antisymm hns
  apply WithTop.coe_le_coe.mp
  rw [← hs,hphys]
  exact hraw

include R hlx hxu hI in
/-- Every finite-time exit indicator stabilizes correctly for the actual
common process, including at a finite exit endpoint. -/
theorem clock_indicator_eventually : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, ∀ᶠ n : ℕ in atTop,
    (s ≤ F.clock n ω ↔ (s : WithTop ℝ≥0) ≤ F.exitTime ω) := by
  filter_upwards [F.clock_monotone R hlx hxu hI,F.finite_exit_eventually_clock R hlx hxu hI]
    with ω hm hs s
  by_cases hle : (s : WithTop ℝ≥0) ≤ F.exitTime ω
  · rcases lt_or_eq_of_le hle with hlt | he
    · obtain ⟨N,hN⟩ := lt_iSup_iff.mp hlt
      apply eventually_atTop.mpr
      exact ⟨N,fun n hn => iff_of_true ((WithTop.coe_lt_coe.mp hN).le.trans (hm hn)) hle⟩
    · filter_upwards [hs s he.symm] with n hn
      exact iff_of_true (hn ▸ le_rfl) hle
  · exact Eventually.of_forall fun n => iff_of_false
      (fun hn => hle ((WithTop.coe_le_coe.mpr hn).trans (le_iSup (fun m => (F.clock m ω : WithTop ℝ≥0)) n))) hle

end InterlacingDiffusions.Stochastic.ScalarCompactHorizonFamily
