module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorSurvival
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftClock
public import InterlacingDiffusions.Stochastic.OneWallExistenceConsistencyClocks
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! The actual conservative path obtained by absorbing a continuous coordinate
permanently at its first spatial exit from a compact interval. -/

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic.ScalarStartLaw

namespace InterlacingDiffusions.Stochastic

/-- Changing a cap truncates the same closed exit, with no change to the
spatial sensor. -/
theorem boundedClosedExitTime_eq_min_of_le {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    {s T : ℝ≥0} (hs : s ≤ T) (ω : Ω) :
    boundedClosedExitTime X s ω = min (boundedClosedExitTime X T ω) s := by
  have h := boundedClosedExitTime_min_sensor_horizon X (fun _ _ => 1) T s ω
  rw [min_eq_right hs] at h
  have hSensor : boundedClosedExitTime (fun t ω => min (X t ω) 1) s ω =
      boundedClosedExitTime X s ω := by
    unfold boundedClosedExitTime
    congr 1
    ext t
    simp [min_le_iff, not_le_of_gt (zero_lt_one : (0 : ℝ) < 1)]
  have hConst : boundedClosedExitTime (Ω := Ω) (fun _ _ => 1) s ω = s := by
    simp [boundedClosedExitTime, not_le_of_gt (zero_lt_one : (0 : ℝ) < 1)]
  rwa [hSensor,hConst] at h

/-- Observe the original path at its first spatial exit or at the
observation time if it is still alive there. This is a conservative path
with the exit value retained for every later time. -/
def compactAbsorb {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (l u : ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  X (scalarInteriorExit X l u t ω) ω

/-- Any larger finite cap yields the same value for the conservative path. -/
theorem compactAbsorb_eq_at_cap {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (l u : ℝ)
    {t T : ℝ≥0} (ht : t ≤ T) (ω : Ω) :
    compactAbsorb X l u t ω = X (min (scalarInteriorExit X l u T ω) t) ω := by
  rw [compactAbsorb, scalarInteriorExit,
    boundedClosedExitTime_eq_min_of_le _ ht]
  rfl

/-- There is no artificial killing at the cap. Even an exact hit at the
observation keeps the hit value. -/
theorem compactAbsorb_initial {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (l u : ℝ) (ω : Ω) :
    compactAbsorb X l u 0 ω = X 0 ω := by
  rw [compactAbsorb]
  exact congrArg (fun s => X s ω) (le_antisymm (boundedClosedExitTime_le _ _ _) zero_le)

theorem compactAbsorb_continuous {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (l u : ℝ)
    (ω : Ω) (hc : Continuous (fun t => X t ω)) :
    Continuous (fun t => compactAbsorb X l u t ω) := by
  rw [continuous_iff_continuousAt]
  intro t
  have ht : t < t+1 := lt_add_of_pos_right _ (by norm_num)
  have h := (hc.comp (continuous_const.min continuous_id)).continuousAt (x := t)
      (f := fun s => X (min (scalarInteriorExit X l u (t+1) ω) s) ω)
  apply h.congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds ht] with s hs
  exact compactAbsorb_eq_at_cap X l u hs.le ω

/-- The genuine absorbed path is strongly adapted on the original
filtration, since the spatial observation clock is bounded by evaluation. -/
theorem compactAbsorb_stronglyAdapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → ℝ)
    (ha : StronglyAdapted ℱ X) (hc : ∀ ω, Continuous (fun t => X t ω))
    (l u : ℝ) : StronglyAdapted ℱ (compactAbsorb X l u) := by
  intro t
  have hτ := scalarInteriorExit_isStoppingTime ℱ X l u t ha hc
  have h := stronglyMeasurable_stoppedValue_of_le (ha.isStronglyProgressive_of_continuous hc)
    hτ (fun ω => WithTop.coe_le_coe.mpr (boundedClosedExitTime_le _ _ _))
  have he : stoppedValue X (fun ω => (scalarInteriorExit X l u t ω : WithTop ℝ≥0)) =
      compactAbsorb X l u t := by
    funext ω
    simp only [stoppedValue, WithTop.untopA_eq_untop WithTop.coe_ne_top,
      WithTop.untop_coe, compactAbsorb]
  rw [← he]
  exact h

/-- A path starting outside the strict interval is immediately frozen,
including both endpoint starts. -/
theorem compactAbsorb_eq_initial_of_notMem {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    (l u : ℝ) (ω : Ω) (h₀ : X 0 ω ∉ Ioo l u) (t : ℝ≥0) :
    compactAbsorb X l u t ω = X 0 ω := by
  have hh : scalarInteriorSensor X l u 0 ω ≤ 0 := by
    by_contra! h
    exact h₀ ⟨sub_pos.mp (lt_min_iff.mp h).1, sub_pos.mp (lt_min_iff.mp h).2⟩
  have hτ : scalarInteriorExit X l u t ω = 0 := by
    apply le_antisymm _ zero_le
    exact csInf_le ⟨0, fun _ _ => zero_le⟩ (Or.inl ⟨zero_le,hh⟩)
  rw [compactAbsorb,hτ]

/-- The actual compact absorbed readout preserves the compact state space. -/
theorem compactAbsorb_mem_Icc_of_initial_mem {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    (l u : ℝ) (ω : Ω) (hc : Continuous (fun t => X t ω))
    (h₀ : X 0 ω ∈ Icc l u) (t : ℝ≥0) :
    compactAbsorb X l u t ω ∈ Icc l u := by
  by_cases ht : t = 0
  · simpa only [ht, compactAbsorb_initial] using h₀
  by_cases hI : X 0 ω ∈ Ioo l u
  · exact scalarInteriorExit_bounds X l u t ω hc (pos_iff_ne_zero.mpr ht) hI.1 hI.2 le_rfl
  · rwa [compactAbsorb_eq_initial_of_notMem X l u ω hI t]

/-- Pathwise restart of actual absorption. Interior values use the newly
shifted input. A hit endpoint is kept permanently, even when first hit
occurs at the shift time itself. -/
theorem compactAbsorb_timeShift {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    (l u : ℝ) (r t : ℝ≥0) (ω : Ω) (hc : Continuous (fun s => X s ω)) :
    compactAbsorb X l u (r+t) ω =
      if compactAbsorb X l u r ω ∈ Ioo l u then
        compactAbsorb (fun s ω' => X (r+s) ω') l u t ω
      else compactAbsorb X l u r ω := by
  let τ := scalarInteriorExit X l u (r+t) ω
  let y := compactAbsorb X l u r ω
  have hrt : r ≤ r+t := le_add_of_nonneg_right zero_le
  have hy : y = X (min τ r) ω := compactAbsorb_eq_at_cap X l u hrt ω
  by_cases hY : y ∈ Ioo l u
  · rw [ite_eq_left hY]
    have hrτ : r ≤ τ := by
      by_contra! h
      have hz := boundedClosedExitTime_touch (scalarInteriorSensor X l u) (r+t) ω
        (scalarInteriorSensor_continuous X l u ω hc) (h.trans_le hrt)
      rw [hy, min_eq_left h.le] at hY
      exact hz.not_gt (lt_min (sub_pos.mpr hY.1) (sub_pos.mpr hY.2))
    have hEq := scalarInteriorExit_timeShift X l u (r+t) r ω hc hrτ
    rw [add_tsub_cancel_left] at hEq
    change X τ ω = X (r+scalarInteriorExit (fun s ω' => X (r+s) ω') l u t ω) ω
    rw [hEq, add_tsub_cancel_of_le hrτ]
  · rw [ite_eq_right hY]
    have hτr : τ ≤ r := by
      by_contra! h
      have hz := boundedClosedExitTime_before (scalarInteriorSensor X l u) (r+t) ω r h
      rw [hy,min_eq_right h.le] at hY
      exact hY ⟨sub_pos.mp (lt_min_iff.mp hz).1, sub_pos.mp (lt_min_iff.mp hz).2⟩
    change X τ ω = y
    rw [hy,min_eq_left hτr]

/-- Before absorption the retained and original state are the same.
Conversely, a previously hit boundary cannot move back into the interior. -/
theorem compactAbsorb_eq_eval_of_mem {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    (l u : ℝ) (r : ℝ≥0) (ω : Ω) (hc : Continuous (fun t => X t ω))
    (h : compactAbsorb X l u r ω ∈ Ioo l u) :
    compactAbsorb X l u r ω = X r ω := by
  let τ := scalarInteriorExit X l u r ω
  have hτr : τ ≤ r := boundedClosedExitTime_le _ _ _
  have he : τ = r := by
    by_contra! hne
    have hz := boundedClosedExitTime_touch (scalarInteriorSensor X l u) r ω
      (scalarInteriorSensor_continuous X l u ω hc) (lt_of_le_of_ne hτr hne)
    exact hz.not_gt (lt_min (sub_pos.mpr h.1) (sub_pos.mpr h.2))
  exact congrArg (fun t => X t ω) he

/-- Absorption depends only on the literal sample trajectory. -/
theorem compactAbsorb_congr_sample {Ω Ω' : Type*} (X : ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Ω' → ℝ)
    (ω : Ω) (ω' : Ω') (he : ∀ t, X t ω = Y t ω') (l u : ℝ) (t : ℝ≥0) :
    compactAbsorb X l u t ω = compactAbsorb Y l u t ω' := by
  have hτ : scalarInteriorExit X l u t ω = scalarInteriorExit Y l u t ω' := by
    unfold scalarInteriorExit boundedClosedExitTime
    congr 1
    ext r
    simp only [mem_union, mem_ofPred_eq, mem_singleton_iff, scalarInteriorSensor, he]
  rw [compactAbsorb, compactAbsorb, hτ, he]

/-- Borel operator on genuine continuous inputs implementing permanent
compact absorption. -/
def compactAbsorbContinuousPath (l u : ℝ) (w : ContinuousMap ℝ≥0 ℝ) : ContinuousMap ℝ≥0 ℝ :=
  ⟨fun t => compactAbsorb (fun t w => w t) l u t w,
    compactAbsorb_continuous (fun t w => w t) l u w w.continuous⟩

theorem measurable_compactAbsorbContinuousPath (l u : ℝ) :
    Measurable (compactAbsorbContinuousPath l u) := by
  let Ω := ContinuousMap ℝ≥0 ℝ
  let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω) :=
    Filtration.const ℝ≥0 inferInstance le_rfl
  have ha : StronglyAdapted ℱ (fun (t : ℝ≥0) (w : Ω) => w t) :=
    fun t => (ContinuousMap.measurable_eval t).stronglyMeasurable
  exact ContinuousMap.measurable_iff_eval.mpr fun t =>
    (((compactAbsorb_stronglyAdapted ℱ _ ha (fun w => w.continuous) l u) t).mono
      (ℱ.le t)).measurable

end InterlacingDiffusions.Stochastic
