module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftOneWall
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKillingMap
public import InterlacingDiffusions.Analysis.ScalarDiffusionClock

/-! Measurable killing at the artificial endpoint of a reflected chart. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic.ScalarWeakLaw

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- A bounded detector with the same first nonpositive time as the
true half-line distance from the artificial cutoff. -/
def halfLinePathDetector (right : Bool) (c : ℝ) (w : RealPath) : RealPath :=
  fun t => min 1 (if right then w t-c else c-w t)

theorem halfLinePathDetector_measurable (right : Bool) (c : ℝ) :
    Measurable (halfLinePathDetector right c) := by
  apply Measurable.of_eval
  intro t
  cases right
  · change Measurable (fun w : RealPath => min 1 (c-w t))
    exact measurable_const.min (measurable_const.sub (measurable_pi_apply t))
  · change Measurable (fun w : RealPath => min 1 (w t-c))
    exact measurable_const.min ((measurable_pi_apply t : Measurable (fun w : RealPath => w t)).sub_const c)

/-- The measurable raw-path cutoff of the half-line detector. On continuous
paths this is exactly the capped hit of the artificial endpoint. -/
def halfLinePathExit (right : Bool) (c : ℝ) (T : ℝ≥0) (w : RealPath) : ℝ≥0 :=
  pathExit 0 2 T (halfLinePathDetector right c w)

theorem halfLinePathExit_measurable (right : Bool) (c : ℝ) (T : ℝ≥0) :
    Measurable (halfLinePathExit right c T) :=
  (pathExit_measurable 0 2 T).comp (halfLinePathDetector_measurable right c)

theorem halfLinePathExit_eq {Ω : Type*} (right : Bool) (c : ℝ)
    (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) (hc : Continuous (fun t => X t ω)) :
    halfLinePathExit right c T (fun t => X t ω) = halfLineExitClock right c X T ω := by
  let f := halfLinePathDetector right c (fun t => X t ω)
  have hf : Continuous f := continuous_const.min (halfLineSensor_continuous right c X ω hc)
  unfold halfLinePathExit
  rw [pathExit_eq 0 2 T f hf]
  change boundedClosedExitTime (fun t (_ : Unit) => min (f t - 0) (2 - f t)) T () = _
  have hDet (t : ℝ≥0) : f t = min 1 (halfLineSensor right c X t ω) := rfl
  have hEq (t : ℝ≥0) : min (f t - 0) (2 - f t) = f t := by
    have hle : f t ≤ 1 := (hDet t).trans_le (min_le_left _ _)
    rw [sub_zero,min_eq_left (by linarith only [hle])]
  have hSet : {t : ℝ≥0 | t ≤ T ∧ min (f t - 0) (2-f t) ≤ 0} =
      {t : ℝ≥0 | t ≤ T ∧ halfLineSensor right c X t ω ≤ 0} := by
    ext t
    change (t ≤ T ∧ min (f t - 0) (2-f t) ≤ 0) ↔ _
    rw [hEq,hDet,min_le_iff]
    norm_num
  unfold halfLineExitClock boundedClosedExitTime
  rw [hSet]

/-- Under a deterministic elapsed cap, surviving two successive periods is
exactly surviving the original cap on the literal restarted continuous path. -/
theorem halfLineExitClock_survival_stoppingShift_iff {Ω : Type*} (right : Bool) (c : ℝ)
    (X : ℝ≥0 → Ω → ℝ) (U T t : ℝ≥0) (r : Ω → ℝ≥0) (ω : Ω)
    (hc : Continuous (fun s => X s ω)) (hH : r ω+T ≤ U) (ht : t < T) :
    r ω+t < halfLineExitClock right c X U ω ↔
      r ω < halfLineExitClock right c X U ω ∧
      t < halfLineExitClock right c (fun s ω => X (r ω+min s T) ω) T ω := by
  let τ := halfLineExitClock right c X U ω
  let Y := stoppedShiftIntegrand X r
  let Yc := fun s ω => X (r ω+min s T) ω
  have hR : r ω ≤ U := (show r ω ≤ r ω+T from le_self_add).trans hH
  have hT : T ≤ U-r ω := (le_tsub_iff_left hR).mpr (by simpa only [add_comm] using hH)
  have hPath : halfLineExitClock right c Yc T ω = halfLineExitClock right c Y T ω := by
    apply boundedClosedExitTime_eq_of_prefix
    · exact halfLineSensor_continuous right c Yc ω
        (hc.comp (continuous_const.add (continuous_id.min continuous_const)))
    · exact halfLineSensor_continuous right c Y ω (hc.comp (continuous_const.add continuous_id))
    · intro s hs
      have hsT : s ≤ T := hs.trans (halfLineExitClock_le right c Yc T ω)
      cases right <;> simp only [halfLineSensor,Yc,Y,stoppedShiftIntegrand,min_eq_left hsT]
  have hClock (hs : r ω ≤ τ) : halfLineExitClock right c Y T ω = min T (τ-r ω) := by
    rw [show halfLineExitClock right c Y T ω =
        min T (halfLineExitClock right c Y (U-r ω) ω) from
      boundedClosedExitTime_prefix (halfLineSensor right c Y) T (U-r ω) hT ω]
    rw [halfLineExitClock_stoppingShift right c X U r ω hc hs]
  change r ω+t < τ ↔ r ω < τ ∧ t < halfLineExitClock right c Yc T ω
  rw [hPath]
  constructor
  · intro h
    have hs : r ω < τ := (show r ω ≤ r ω+t from le_self_add).trans_lt h
    exact ⟨hs,by rw [hClock hs.le,lt_min_iff,lt_tsub_iff_left_of_le hs.le]; exact ⟨ht,h⟩⟩
  · rintro ⟨hs,hs'⟩
    rw [hClock hs.le,lt_min_iff,lt_tsub_iff_left_of_le hs.le] at hs'
    exact hs'.2

end InterlacingDiffusions.Stochastic.ScalarStartLaw
