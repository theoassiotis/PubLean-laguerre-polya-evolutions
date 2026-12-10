module

public import InterlacingDiffusions.Stochastic.YamadaWatanabeLifetimeClocks
public import InterlacingDiffusions.Stochastic.PositiveClosedExit
import Mathlib.Tactic

/-! Actual wall-gap and physical-boundary clocks for a finite open interval.
All clock geometry and exhaustion below concern the literal raw closed exits. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- Positive exactly while both walls are strictly ordered in the physical
open interval. -/
def openIntervalWallSensor {Ω : Type*} (l u : Ω → C(ℝ≥0, ℝ)) (a c : ℝ) : ℝ≥0 → Ω → ℝ :=
  fun t ω => min (u ω t - l ω t) (min (l ω t - a) (c - u ω t))

/-- Actual first wall collision or loss of the physical open interval. -/
def openIntervalWallLifetime {Ω : Type*} (l u : Ω → C(ℝ≥0, ℝ)) (a c : ℝ) (ω : Ω) : WithTop ℝ≥0 :=
  sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' {t | openIntervalWallSensor l u a c t ω ≤ 0})

def openIntervalWallBuffer (η : ℝ≥0) (n : ℕ) : ℝ := (η : ℝ) / (n+1 : ℝ)

def openIntervalWallCutoffSensor {Ω : Type*} (l u : Ω → C(ℝ≥0, ℝ))
    (a c : ℝ) (η : ℝ≥0) (n : ℕ) : ℝ≥0 → Ω → ℝ :=
  fun t ω => openIntervalWallSensor l u a c t ω - openIntervalWallBuffer η n

def openIntervalWallClock {Ω : Type*} (l u : Ω → C(ℝ≥0, ℝ))
    (a c : ℝ) (η : ℝ≥0) (n : ℕ) : Ω → ℝ≥0 :=
  boundedClosedExitTime (openIntervalWallCutoffSensor l u a c η n) (n+1 : ℝ≥0)

variable {Ω : Type*}

theorem openIntervalWallBuffer_pos (η : ℝ≥0) (hη : 0 < η) (n : ℕ) :
    0 < openIntervalWallBuffer η n := by
  unfold openIntervalWallBuffer
  exact div_pos (by exact_mod_cast hη) (by positivity)

theorem openIntervalWallBuffer_antitone (η : ℝ≥0) : Antitone (openIntervalWallBuffer η) := by
  intro i j hij
  exact div_le_div_of_nonneg_left η.coe_nonneg (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hij 1)

theorem openIntervalWallBuffer_le (η : ℝ≥0) (n : ℕ) : openIntervalWallBuffer η n ≤ (η : ℝ) := by
  have h := openIntervalWallBuffer_antitone η (Nat.zero_le n)
  simpa [openIntervalWallBuffer] using h

theorem openIntervalWallSensor_continuous (l u : Ω → C(ℝ≥0, ℝ)) (a c : ℝ) (ω : Ω) :
    Continuous (fun t => openIntervalWallSensor l u a c t ω) :=
  ((u ω).continuous.sub (l ω).continuous).min
    (((l ω).continuous.sub continuous_const).min (continuous_const.sub (u ω).continuous))

theorem openIntervalWallCutoffSensor_continuous (l u : Ω → C(ℝ≥0, ℝ))
    (a c : ℝ) (η : ℝ≥0) (n : ℕ) (ω : Ω) :
    Continuous (fun t => openIntervalWallCutoffSensor l u a c η n t ω) :=
  (openIntervalWallSensor_continuous l u a c ω).sub continuous_const

theorem openIntervalWallCutoffSensor_adapted {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (l u : Ω → C(ℝ≥0, ℝ)) (hl : Adapted ℱ (fun t ω => l ω t))
    (hu : Adapted ℱ (fun t ω => u ω t)) (a c : ℝ) (η : ℝ≥0) (n : ℕ) :
    StronglyAdapted ℱ (openIntervalWallCutoffSensor l u a c η n) := by
  intro t
  have hm := (continuous_fst.min continuous_snd).comp_stronglyMeasurable
    (((hl t).stronglyMeasurable.sub (stronglyMeasurable_const (b := a))).prodMk
      ((stronglyMeasurable_const (b := c)).sub (hu t).stronglyMeasurable))
  exact ((continuous_fst.min continuous_snd).comp_stronglyMeasurable
    (((hu t).stronglyMeasurable.sub (hl t).stronglyMeasurable).prodMk hm)).sub stronglyMeasurable_const

theorem openIntervalWallClock_isStoppingTime {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (l u : Ω → C(ℝ≥0, ℝ)) (hl : Adapted ℱ (fun t ω => l ω t))
    (hu : Adapted ℱ (fun t ω => u ω t)) (a c : ℝ) (η : ℝ≥0) (n : ℕ) :
    IsStoppingTime ℱ (fun ω => (openIntervalWallClock l u a c η n ω : WithTop ℝ≥0)) :=
  boundedClosedExitTime_isStoppingTime_of_continuous ℱ _
    (openIntervalWallCutoffSensor_adapted ℱ l u hl hu a c η n)
    (openIntervalWallCutoffSensor_continuous l u a c η n) (n+1)

theorem openIntervalWallClock_le (l u : Ω → C(ℝ≥0, ℝ)) (a c : ℝ) (η : ℝ≥0)
    (n : ℕ) (ω : Ω) : openIntervalWallClock l u a c η n ω ≤ (n+1 : ℝ≥0) :=
  boundedClosedExitTime_le _ _ _

theorem openIntervalWallClock_mono (l u : Ω → C(ℝ≥0, ℝ)) (a c : ℝ) (η : ℝ≥0) (ω : Ω) :
    Monotone (fun n => openIntervalWallClock l u a c η n ω) := by
  intro i j hij
  have hq : ∀ t, openIntervalWallCutoffSensor l u a c η i t ω ≤
      openIntervalWallCutoffSensor l u a c η j t ω := fun t =>
    sub_le_sub_left (openIntervalWallBuffer_antitone η hij) _
  exact (yw_closed_exit_antitone_sensor _ _ (i+1) ω hq).trans
    (boundedClosedExitTime_mono _ (i+1) (j+1) (by exact_mod_cast Nat.add_le_add_right hij 1) ω)

/-- Actual geometry includes a clock that vanishes because the initial wall
 gap is smaller than the threshold. The physical buffer remains valid there. -/
theorem openIntervalWallClock_prefix_bounds (l u : Ω → C(ℝ≥0, ℝ))
    (a c : ℝ) (η : ℝ≥0) (hη : 0 < η) (hgap : ∀ ω, l ω 0 < u ω 0)
    (hbufL : ∀ ω, a + 2*(η : ℝ) ≤ l ω 0) (hbufU : ∀ ω, u ω 0 ≤ c - 2*(η : ℝ))
    (n : ℕ) (ω : Ω) (t : ℝ≥0) (ht : t ≤ openIntervalWallClock l u a c η n ω) :
    l ω t < u ω t ∧ a + openIntervalWallBuffer η n ≤ l ω t ∧
      u ω t ≤ c - openIntervalWallBuffer η n := by
  have hδ := openIntervalWallBuffer_pos η hη n
  by_cases hz : openIntervalWallClock l u a c η n ω = 0
  · have ht0 : t = 0 := le_antisymm (hz ▸ ht) bot_le
    subst t
    have hb := openIntervalWallBuffer_le η n
    exact ⟨hgap ω, by linarith [hbufL ω, η.coe_nonneg], by linarith [hbufU ω, η.coe_nonneg]⟩
  have hq : 0 ≤ openIntervalWallCutoffSensor l u a c η n t ω := by
    have hm : MapsTo (fun r => openIntervalWallCutoffSensor l u a c η n r ω)
        (Ico 0 (openIntervalWallClock l u a c η n ω)) (Ici 0) :=
      fun r hr => (boundedClosedExitTime_before _ (n+1) ω r hr.2).le
    apply hm.closure_left (openIntervalWallCutoffSensor_continuous l u a c η n ω) isClosed_Ici
    rw [closure_Ico (Ne.symm hz)]
    exact ⟨bot_le, ht⟩
  change 0 ≤ min _ (min _ _) - _ at hq
  have hg := min_le_left (u ω t - l ω t) (min (l ω t - a) (c - u ω t))
  have hL := (min_le_right (u ω t - l ω t) (min (l ω t - a) (c - u ω t))).trans (min_le_left _ _)
  have hU := (min_le_right (u ω t - l ω t) (min (l ω t - a) (c - u ω t))).trans (min_le_right _ _)
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Before the literal physical exit every earlier actual sensor is positive. -/
theorem openIntervalWallLifetime_before (l u : Ω → C(ℝ≥0, ℝ)) (a c : ℝ) (ω : Ω)
    (t s : ℝ≥0) (ht : (t : WithTop ℝ≥0) < openIntervalWallLifetime l u a c ω) (hs : s ≤ t) :
    0 < openIntervalWallSensor l u a c s ω := by
  by_contra! h
  have he : openIntervalWallLifetime l u a c ω ≤ (s : WithTop ℝ≥0) := sInf_le ⟨s, h, rfl⟩
  exact (not_le_of_gt ht) (he.trans (WithTop.coe_le_coe.mpr hs))

/-- Actual compact positivity proves exhaustion; no exhaustion hypothesis. -/
theorem openIntervalWallClock_covers_before (l u : Ω → C(ℝ≥0, ℝ)) (a c : ℝ)
    (η : ℝ≥0) (hη : 0 < η) (ω : Ω) (t : ℝ≥0)
    (ht : (t : WithTop ℝ≥0) < openIntervalWallLifetime l u a c ω) :
    ∃ n : ℕ, t ≤ openIntervalWallClock l u a c η n ω := by
  let g := fun s : ℝ≥0 => openIntervalWallSensor l u a c s ω
  obtain ⟨s, hs, hmin⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) t)).exists_isMinOn
    ⟨0, bot_le, bot_le⟩ (openIntervalWallSensor_continuous l u a c ω).continuousOn
  have hpos : 0 < g s := openIntervalWallLifetime_before l u a c ω t s ht hs.2
  have hηr : (0 : ℝ) < η := by exact_mod_cast hη
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos hpos hηr)
  have hδn : openIntervalWallBuffer η n < g s := by
    have h := (lt_div_iff₀ hηr).mp hn
    simpa only [openIntervalWallBuffer, div_eq_mul_inv, one_mul, mul_comm] using h
  let N := max n ⌈(t : ℝ)⌉₊
  have htN : t ≤ (N+1 : ℝ≥0) := by
    have hc : (t : ℝ) ≤ (⌈(t : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
    have hmax : (⌈(t : ℝ)⌉₊ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    exact_mod_cast (by linarith : (t : ℝ) ≤ (N : ℝ) + 1)
  have hscale := openIntervalWallBuffer_antitone η (show n ≤ N from le_max_left _ _)
  have hq (r : ℝ≥0) (hr : r ≤ t) : 0 < openIntervalWallCutoffSensor l u a c η N r ω := by
    have hgr := hmin ⟨bot_le, hr⟩
    change g s ≤ g r at hgr
    change 0 < g r - openIntervalWallBuffer η N
    linarith
  refine ⟨N, ?_⟩
  apply le_csInf ⟨(N+1 : ℝ≥0), Or.inr (mem_singleton _)⟩
  intro r hr
  rcases hr with ⟨_hrN, hzero⟩ | hr
  · by_cases htr : t ≤ r
    · exact htr
    · exact False.elim (not_le_of_gt (hq r (le_of_lt (lt_of_not_ge htr))) hzero)
  · exact (mem_singleton_iff.mp hr) ▸ htN

/-- The actual randomly frozen walls stay adapted to the same filtration. -/
theorem openIntervalWallClock_stopped_adapted {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (l u : Ω → C(ℝ≥0, ℝ)) (hl : Adapted ℱ (fun t ω => l ω t))
    (hu : Adapted ℱ (fun t ω => u ω t)) (a c : ℝ) (η : ℝ≥0) (n : ℕ) :
    StronglyAdapted ℱ (fun t ω => Reflection.stoppedContinuous (l ω) (openIntervalWallClock l u a c η n ω) t) ∧
    StronglyAdapted ℱ (fun t ω => Reflection.stoppedContinuous (u ω) (openIntervalWallClock l u a c η n ω) t) := by
  have hτ := openIntervalWallClock_isStoppingTime ℱ l u hl hu a c η n
  have hls := hl.stronglyAdapted.stoppedProcess (fun ω => (l ω).continuous) hτ
  have hus := hu.stronglyAdapted.stoppedProcess (fun ω => (u ω).continuous) hτ
  have hel : stoppedProcess (fun t ω => l ω t) (fun ω => (openIntervalWallClock l u a c η n ω : WithTop ℝ≥0)) =
      (fun t ω => Reflection.stoppedContinuous (l ω) (openIntervalWallClock l u a c η n ω) t) := by
    funext t ω
    simp only [stoppedProcess, ← WithTop.coe_min, WithTop.untopA, WithTop.untopD_coe]
    rfl
  have heu : stoppedProcess (fun t ω => u ω t) (fun ω => (openIntervalWallClock l u a c η n ω : WithTop ℝ≥0)) =
      (fun t ω => Reflection.stoppedContinuous (u ω) (openIntervalWallClock l u a c η n ω) t) := by
    funext t ω
    simp only [stoppedProcess, ← WithTop.coe_min, WithTop.untopA, WithTop.untopD_coe]
    rfl
  exact ⟨hel ▸ hls, heu ▸ hus⟩



/-- The subtraction representation is exactly the three literal cutoff
thresholds, not an assumed equivalent clock. -/
theorem openIntervalWallCutoffSensor_eq (l u : Ω → C(ℝ≥0, ℝ))
    (a c : ℝ) (η : ℝ≥0) (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    openIntervalWallCutoffSensor l u a c η n t ω =
      min (u ω t - l ω t - openIntervalWallBuffer η n)
        (min (l ω t - (a + openIntervalWallBuffer η n))
          ((c - openIntervalWallBuffer η n) - u ω t)) := by
  unfold openIntervalWallCutoffSensor openIntervalWallSensor
  rw [← min_sub_sub_right, ← min_sub_sub_right]
  congr 2 <;> ring

/-- Every actual interior clock precedes the literal physical-exit lifetime. -/
theorem openIntervalWallClock_le_lifetime (l u : Ω → C(ℝ≥0, ℝ))
    (a c : ℝ) (η : ℝ≥0) (hη : 0 < η) (hgap : ∀ ω, l ω 0 < u ω 0)
    (hbufL : ∀ ω, a + 2*(η : ℝ) ≤ l ω 0) (hbufU : ∀ ω, u ω 0 ≤ c - 2*(η : ℝ))
    (n : ℕ) (ω : Ω) :
    (openIntervalWallClock l u a c η n ω : WithTop ℝ≥0) ≤ openIntervalWallLifetime l u a c ω := by
  apply le_sInf
  rintro _ ⟨s, hs, rfl⟩
  by_contra! h
  have hsc : s ≤ openIntervalWallClock l u a c η n ω := (WithTop.coe_lt_coe.mp h).le
  have hb := openIntervalWallClock_prefix_bounds l u a c η hη hgap hbufL hbufU n ω s hsc
  have hδ := openIntervalWallBuffer_pos η hη n
  have hp : 0 < openIntervalWallSensor l u a c s ω := by
    apply lt_min (sub_pos.mpr hb.1)
    apply lt_min <;> linarith [hb.2.1, hb.2.2]
  exact (not_le_of_gt hp) hs

/-- The physical lifetime is nonzero on every initial strictly separated,
physically buffered sample; the construction is not a vacuous time0 claim. -/
theorem openIntervalWallLifetime_pos (l u : Ω → C(ℝ≥0, ℝ))
    (a c : ℝ) (η : ℝ≥0) (hη : 0 < η) (hgap : ∀ ω, l ω 0 < u ω 0)
    (hbufL : ∀ ω, a + 2*(η : ℝ) ≤ l ω 0) (hbufU : ∀ ω, u ω 0 ≤ c - 2*(η : ℝ))
    (ω : Ω) : 0 < openIntervalWallLifetime l u a c ω := by
  have hηr : (0 : ℝ) < η := by exact_mod_cast hη
  have hp : 0 < openIntervalWallSensor l u a c 0 ω := by
    apply lt_min (sub_pos.mpr (hgap ω))
    apply lt_min <;> linarith [hbufL ω, hbufU ω]
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos hp hηr)
  have hδ : openIntervalWallBuffer η n < openIntervalWallSensor l u a c 0 ω := by
    have h := (lt_div_iff₀ hηr).mp hn
    simpa only [openIntervalWallBuffer, div_eq_mul_inv, one_mul, mul_comm] using h
  have hpos : 0 < openIntervalWallClock l u a c η n ω :=
    boundedClosedExitTime_pos_of_positive_initial _ (n+1) ω
      (openIntervalWallCutoffSensor_continuous l u a c η n ω) (sub_pos.mpr hδ) (by positivity)
  exact (WithTop.coe_lt_coe.mpr hpos).trans_le
    (openIntervalWallClock_le_lifetime l u a c η hη hgap hbufL hbufU n ω)

end InterlacingDiffusions.Stochastic
