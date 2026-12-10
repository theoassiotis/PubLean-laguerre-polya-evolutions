module

public import InterlacingDiffusions.Stochastic.YamadaWatanabeLifetime
public import InterlacingDiffusions.Stochastic.ContinuousClosedExit
import Mathlib.Tactic

/-! Actual bounded time, wall-norm and positive-gap clocks for local reflected
existence before the true first wall touch. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- Literal combined gap/norm sensor. Small initial gaps may give cutoff0;
the original walls are still strictly separated at that time. -/
def ywLifetimeSensor {Ω : Type*} (l u : Ω → C(ℝ≥0, ℝ)) (M : ℝ≥0) (n : ℕ) : ℝ≥0 → Ω → ℝ :=
  fun t ω => min (u ω t - l ω t - 1 / (n+1 : ℝ))
    ((M : ℝ) + n + 1 - (‖l ω t‖ + ‖u ω t‖))

/-- A true bounded closed-exit clock, capped at n+1. -/
def ywLifetimeClock {Ω : Type*} (l u : Ω → C(ℝ≥0, ℝ)) (M : ℝ≥0) (n : ℕ) : Ω → ℝ≥0 :=
  boundedClosedExitTime (ywLifetimeSensor l u M n) (n+1 : ℝ≥0)



variable {Ω : Type*}

theorem ywLifetimeSensor_continuous (l u : Ω → C(ℝ≥0, ℝ)) (M : ℝ≥0) (n : ℕ) (ω : Ω) :
    Continuous (fun t => ywLifetimeSensor l u M n t ω) :=
  (((u ω).continuous.sub (l ω).continuous).sub continuous_const).min
    (continuous_const.sub ((l ω).continuous.norm.add (u ω).continuous.norm))

theorem ywLifetimeSensor_adapted {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (l u : Ω → C(ℝ≥0, ℝ)) (hl : Adapted ℱ (fun t ω => l ω t))
    (hu : Adapted ℱ (fun t ω => u ω t)) (M : ℝ≥0) (n : ℕ) :
    StronglyAdapted ℱ (ywLifetimeSensor l u M n) := by
  intro t
  exact (continuous_fst.min continuous_snd).comp_stronglyMeasurable
    ((((hu t).stronglyMeasurable.sub (hl t).stronglyMeasurable).sub stronglyMeasurable_const).prodMk
      (stronglyMeasurable_const.sub ((hl t).stronglyMeasurable.norm.add (hu t).stronglyMeasurable.norm)))

/-- Actual original-filtration stopping, from everywhere continuous walls. -/
theorem ywLifetimeClock_isStoppingTime {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (l u : Ω → C(ℝ≥0, ℝ)) (hl : Adapted ℱ (fun t ω => l ω t))
    (hu : Adapted ℱ (fun t ω => u ω t)) (M : ℝ≥0) (n : ℕ) :
    IsStoppingTime ℱ (fun ω => (ywLifetimeClock l u M n ω : WithTop ℝ≥0)) :=
  boundedClosedExitTime_isStoppingTime_of_continuous ℱ _ (ywLifetimeSensor_adapted ℱ l u hl hu M n)
    (ywLifetimeSensor_continuous l u M n) (n+1)

theorem ywLifetimeClock_le (l u : Ω → C(ℝ≥0, ℝ)) (M : ℝ≥0) (n : ℕ) (ω : Ω) :
    ywLifetimeClock l u M n ω ≤ (n+1 : ℝ≥0) := boundedClosedExitTime_le _ _ _

theorem ywLifetimeSensor_mono (l u : Ω → C(ℝ≥0, ℝ)) (M : ℝ≥0)
    {i j : ℕ} (hij : i ≤ j) (t : ℝ≥0) (ω : Ω) :
    ywLifetimeSensor l u M i t ω ≤ ywLifetimeSensor l u M j t ω := by
  have hscale : 1 / (j+1 : ℝ) ≤ 1 / (i+1 : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hnum : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  exact min_le_min (by linarith) (by linarith)

/-- The literal bounded time/norm/gap clocks are monotone in their index. -/
theorem ywLifetimeClock_mono (l u : Ω → C(ℝ≥0, ℝ)) (M : ℝ≥0) (ω : Ω) :
    Monotone (fun n => ywLifetimeClock l u M n ω) := by
  intro i j hij
  exact (yw_closed_exit_antitone_sensor _ _ (i+1) ω (fun t => ywLifetimeSensor_mono l u M hij t ω)).trans
    (boundedClosedExitTime_mono _ (i+1) (j+1) (by exact_mod_cast Nat.add_le_add_right hij 1) ω)

/-- True prefix geometry, including the cutoff0 case with no uniform
positive initial gap assumption. -/
theorem ywLifetimeClock_prefix_bounds (l u : Ω → C(ℝ≥0, ℝ)) (M : ℝ≥0)
    (hgap : ∀ ω, l ω 0 < u ω 0)
    (hinit : ∀ ω, ‖l ω 0‖ + ‖u ω 0‖ ≤ (M : ℝ)) (n : ℕ) (ω : Ω)
    (t : ℝ≥0) (ht : t ≤ ywLifetimeClock l u M n ω) :
    l ω t < u ω t ∧ ‖l ω t‖ + ‖u ω t‖ ≤ (M : ℝ) + n + 1 := by
  by_cases hz : ywLifetimeClock l u M n ω = 0
  · have ht0 : t = 0 := le_antisymm (hz ▸ ht) bot_le
    subst t
    exact ⟨hgap ω, (hinit ω).trans (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have hq : 0 ≤ ywLifetimeSensor l u M n t ω := by
    have hm : MapsTo (fun r => ywLifetimeSensor l u M n r ω)
        (Ico 0 (ywLifetimeClock l u M n ω)) (Ici 0) :=
      fun r hr => (boundedClosedExitTime_before _ (n+1) ω r hr.2).le
    apply hm.closure_left (ywLifetimeSensor_continuous l u M n ω) isClosed_Ici
    rw [closure_Ico (Ne.symm hz)]
    exact ⟨bot_le, ht⟩
  have hparts := le_min_iff.mp hq
  have hδ : (0 : ℝ) < 1 / (n+1 : ℝ) := by positivity
  constructor <;> linarith only [hparts.1, hparts.2, hδ]

/-- Freezing the true clocks supplies globally strictly separated walls and
the actual deterministic norm envelope required by bounded-prefix existence. -/
theorem ywLifetimeClock_stopped_geometry (l u : Ω → C(ℝ≥0, ℝ)) (M : ℝ≥0)
    (hgap : ∀ ω, l ω 0 < u ω 0)
    (hinit : ∀ ω, ‖l ω 0‖ + ‖u ω 0‖ ≤ (M : ℝ)) (n : ℕ) :
    (∀ ω t, Reflection.stoppedContinuous (l ω) (ywLifetimeClock l u M n ω) t <
      Reflection.stoppedContinuous (u ω) (ywLifetimeClock l u M n ω) t) ∧
    (∀ ω t, ‖Reflection.stoppedContinuous (l ω) (ywLifetimeClock l u M n ω) t‖ +
      ‖Reflection.stoppedContinuous (u ω) (ywLifetimeClock l u M n ω) t‖ ≤ (M : ℝ) + n + 1) :=
  ⟨fun ω t => (ywLifetimeClock_prefix_bounds l u M hgap hinit n ω (min t _) (min_le_right _ _)).1,
    fun ω t => (ywLifetimeClock_prefix_bounds l u M hgap hinit n ω (min t _) (min_le_right _ _)).2⟩

/-- The actual randomly frozen walls stay adapted to the same filtration. -/
theorem ywLifetimeClock_stopped_adapted {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (l u : Ω → C(ℝ≥0, ℝ)) (hl : Adapted ℱ (fun t ω => l ω t))
    (hu : Adapted ℱ (fun t ω => u ω t)) (M : ℝ≥0) (n : ℕ) :
    StronglyAdapted ℱ (fun t ω => Reflection.stoppedContinuous (l ω) (ywLifetimeClock l u M n ω) t) ∧
    StronglyAdapted ℱ (fun t ω => Reflection.stoppedContinuous (u ω) (ywLifetimeClock l u M n ω) t) := by
  have hτ := ywLifetimeClock_isStoppingTime ℱ l u hl hu M n
  have hls := hl.stronglyAdapted.stoppedProcess (fun ω => (l ω).continuous) hτ
  have hus := hu.stronglyAdapted.stoppedProcess (fun ω => (u ω).continuous) hτ
  have hel : stoppedProcess (fun t ω => l ω t) (fun ω => (ywLifetimeClock l u M n ω : WithTop ℝ≥0)) =
      (fun t ω => Reflection.stoppedContinuous (l ω) (ywLifetimeClock l u M n ω) t) := by
    funext t ω
    simp only [stoppedProcess, ← WithTop.coe_min, WithTop.untopA, WithTop.untopD_coe]
    rfl
  have heu : stoppedProcess (fun t ω => u ω t) (fun ω => (ywLifetimeClock l u M n ω : WithTop ℝ≥0)) =
      (fun t ω => Reflection.stoppedContinuous (u ω) (ywLifetimeClock l u M n ω) t) := by
    funext t ω
    simp only [stoppedProcess, ← WithTop.coe_min, WithTop.untopA, WithTop.untopD_coe]
    rfl
  exact ⟨hel ▸ hls, heu ▸ hus⟩

/-- The actual clocks exhaust every strictly pre-touch time. Both wallgap
and wallnorm controls are derived from compactness, not assumed. -/
theorem ywLifetimeClock_covers_before_touch (l u : Ω → C(ℝ≥0, ℝ)) (M : ℝ≥0)
    (ω : Ω) (hgap : l ω 0 < u ω 0) (t : ℝ≥0)
    (ht : (t : WithTop ℝ≥0) < reflectedWallTouch l u ω) :
    ∃ n : ℕ, t ≤ ywLifetimeClock l u M n ω := by
  have htc : (t : WithTop ℝ≥0) < reflectedWallCollapse l u ω := by
    rwa [reflectedWallCollapse_eq_touch l u ω hgap.le]
  let g := fun s : ℝ≥0 => u ω s - l ω s
  have hgc : Continuous g := (u ω).continuous.sub (l ω).continuous
  obtain ⟨s, hs, hmin⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) t)).exists_isMinOn
    ⟨0, bot_le, bot_le⟩ hgc.continuousOn
  have hpos : 0 < g s := sub_pos.mpr (reflectedWallCollapse_before l u ω t s htc hs.2)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
  have hnc : Continuous (fun r : ℝ≥0 => ‖l ω r‖ + ‖u ω r‖) :=
    (l ω).continuous.norm.add (u ω).continuous.norm
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) t)).exists_bound_of_continuousOn hnc.continuousOn
  obtain ⟨k, hk⟩ := exists_nat_gt C
  let N := max n (max k ⌈(t : ℝ)⌉₊)
  have hnN : n ≤ N := le_max_left _ _
  have hkN : k ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have htceil : ⌈(t : ℝ)⌉₊ ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  have htN : t ≤ (N+1 : ℝ≥0) := by
    have hc : (t : ℝ) ≤ (⌈(t : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
    have hmax : (⌈(t : ℝ)⌉₊ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr htceil
    exact_mod_cast (by linarith : (t : ℝ) ≤ (N : ℝ) + 1)
  have hscale : 1 / (N+1 : ℝ) ≤ 1 / (n+1 : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnN 1)
  have hq (r : ℝ≥0) (hr : r ≤ t) : 0 < ywLifetimeSensor l u M N r ω := by
    have hgr := hmin ⟨bot_le, hr⟩
    change g s ≤ g r at hgr
    have hnr := hC r ⟨bot_le, hr⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] at hnr
    have hNk : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hkN
    change 0 < min _ _
    apply lt_min
    · dsimp only [g] at hgr hn
      linarith
    · linarith [M.coe_nonneg]
  refine ⟨N, ?_⟩
  apply le_csInf ⟨(N+1 : ℝ≥0), Or.inr (mem_singleton _)⟩
  intro r hr
  rcases hr with ⟨_hrN, hzero⟩ | hr
  · by_cases htr : t ≤ r
    · exact htr
    · exact False.elim (not_le_of_gt (hq r (le_of_lt (lt_of_not_ge htr))) hzero)
  · exact (mem_singleton_iff.mp hr) ▸ htN

end InterlacingDiffusions.Stochastic
