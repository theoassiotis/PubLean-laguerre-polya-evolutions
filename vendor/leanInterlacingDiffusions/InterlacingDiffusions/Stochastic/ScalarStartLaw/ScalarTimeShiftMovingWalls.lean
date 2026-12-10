module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftStopping
public import InterlacingDiffusions.Reflection.Restart
public import InterlacingDiffusions.Stochastic.StoppedInterlacingWalls
public import InterlacingDiffusions.Stochastic.ReflectedYWOpenIntervalClocks

/-! Exact remaining clocks and translated Stieltjes contacts for moving walls. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Reflection

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- A shifted increasing right-continuous regulator, with the original
value at the shift subtracted. This is defined even on exceptional samples. -/
def restartRegulator (k : StieltjesFunction ℝ≥0) (s : ℝ≥0) : StieltjesFunction ℝ≥0 where
  toFun t := k (s+t) - k s
  mono' _ _ h := sub_le_sub_right (k.mono (add_le_add_right h s)) _
  right_continuous' t := by
    have hc : ContinuousWithinAt (fun r : ℝ≥0 => s+r) (Ici t) t :=
      (continuous_const.add continuous_id).continuousAt.continuousWithinAt
    exact ((k.right_continuous (s+t)).comp hc
      (fun r hr => show s+t ≤ s+r from add_le_add_right hr s)).sub continuousWithinAt_const

@[simp] theorem restartRegulator_apply (k : StieltjesFunction ℝ≥0) (s t : ℝ≥0) :
    restartRegulator k s t = k (s+t) - k s := rfl

theorem continuous_restartRegulator (k : StieltjesFunction ℝ≥0) (hk : Continuous k) (s : ℝ≥0) :
    Continuous (restartRegulator k s) :=
  (hk.comp (continuous_const.add continuous_id)).sub continuous_const

/-- On continuous regulator paths, the tail Stieltjes measure is exactly
the pullback of the original measure under the time translation. -/
theorem restartRegulator_measure (k : StieltjesFunction ℝ≥0) (hk : Continuous k) (s : ℝ≥0) :
    (restartRegulator k s).measure = k.measure.comap (fun t : ℝ≥0 => s+t) := by
  have h : restartRegulator k s = restartStieltjes k hk s := StieltjesFunction.ext fun _ => rfl
  rw [h]
  exact restartStieltjes_measure k hk s

/-- Contact for the regulator on a prefix transports to contact for its
actual increments on the remaining prefix. -/
theorem restartRegulator_contact_on_prefix (k : StieltjesFunction ℝ≥0) (hk : Continuous k)
    (f g : ℝ≥0 → ℝ) (hf : Continuous f) (hg : Continuous g) (s c : ℝ≥0) (hs : s ≤ c)
    (hContact : ∀ᵐ t ∂k.measure.restrict (Iic c), f t = g t) :
    ∀ᵐ t ∂(restartRegulator k s).measure.restrict (Iic (c-s)), f (s+t) = g (s+t) := by
  have hfS := hf.comp (continuous_const.add continuous_id : Continuous (fun t : ℝ≥0 => s+t))
  have hgS := hg.comp (continuous_const.add continuous_id : Continuous (fun t : ℝ≥0 => s+t))
  have hm : MeasurableSet {t | ¬ f t = g t} :=
    (measurableSet_eq_fun hf.measurable hg.measurable).compl
  have hmS : MeasurableSet {t | ¬ f (s+t) = g (s+t)} :=
    (measurableSet_eq_fun hfS.measurable hgS.measurable).compl
  have h0 := ae_iff.mp hContact
  rw [Measure.restrict_apply hm] at h0
  rw [ae_iff, Measure.restrict_apply hmS, restartRegulator_measure k hk s,
    Measure.comap_apply _ (fun _ _ h => add_left_cancel h)
      (fun _ h => measurableSet_add_nnreal_image s h) _ (hmS.inter measurableSet_Iic)]
  apply measure_mono_null _ h0
  rintro _ ⟨t, ⟨hne,ht⟩, rfl⟩
  refine ⟨hne,?_⟩
  change s+t ≤ c
  exact (add_le_add_right (show t ≤ c-s from ht) s).trans_eq (add_tsub_cancel_of_le hs)

/-- For the literal interlacing gap sensor, restart before its first
nonpositive observation restarts the same clock with the remaining cap. -/
theorem interlacingGapExit_stoppingShift {Ω : Type*} {n : ℕ} (δ : ℝ)
    (Y : ℝ≥0 → Ω → Fin (n+1) → ℝ) (T : ℝ≥0) (r : Ω → ℝ≥0) (ω : Ω)
    (hc : Continuous (fun t => Y t ω)) (hs : r ω ≤ interlacingGapExit δ Y T ω) :
    interlacingGapExit δ (fun t ω => Y (r ω+t) ω) (T-r ω) ω =
      interlacingGapExit δ Y T ω - r ω :=
  boundedClosedExitTime_timeShift (interlacingGapSensor δ Y) T (r ω) ω
    (continuous_const.sub ((adjacentGapControl_continuous δ).comp hc)) hs

/-- Shifting the actual frozen-wall trajectories before their exit agrees
pathwise with freezing the restarted live wall at the residual exit. -/
theorem stoppedInterlacingWalls_stoppingShift {Ω : Type*} {n : ℕ} (δ : ℝ)
    (Y : ℝ≥0 → Ω → Fin (n+1) → ℝ) (T : ℝ≥0) (r : Ω → ℝ≥0) (ω : Ω)
    (hc : Continuous (fun t => Y t ω)) (hs : r ω ≤ interlacingGapExit δ Y T ω) (t : ℝ≥0) :
    stoppedInterlacingWalls δ Y T (r ω+t) ω =
      stoppedInterlacingWalls δ (fun t ω => Y (r ω+t) ω) (T-r ω) t ω := by
  simp only [stoppedInterlacingWalls, interlacingGapExit_stoppingShift δ Y T r ω hc hs]
  have h : r ω + min t (interlacingGapExit δ Y T ω - r ω) =
      min (r ω+t) (interlacingGapExit δ Y T ω) := by
    rw [add_min, add_tsub_cancel_of_le hs]
  rw [h]

/-- The literal bounded-wall lifetime sensor also restarts with its
remaining time cap. Its wall margin and spatial cutoff stay fixed. -/
theorem ywLifetimeClock_stoppingShift {Ω : Type*} (l u : Ω → C(ℝ≥0, ℝ))
    (M : ℝ≥0) (n : ℕ) (r : Ω → ℝ≥0) (ω : Ω)
    (hs : r ω ≤ ywLifetimeClock l u M n ω) :
    boundedClosedExitTime
        (ywLifetimeSensor (fun ω => restartContinuous (l ω) (r ω))
          (fun ω => restartContinuous (u ω) (r ω)) M n)
        ((n+1 : ℝ≥0)-r ω) ω =
      ywLifetimeClock l u M n ω - r ω :=
  boundedClosedExitTime_timeShift (ywLifetimeSensor l u M n) (n+1 : ℝ≥0) (r ω) ω
    (ywLifetimeSensor_continuous l u M n ω) hs

/-- The compact exhaustion sensor for open-interval walls has the same
exact remaining-clock identity. -/
theorem openIntervalWallClock_stoppingShift {Ω : Type*} (l u : Ω → C(ℝ≥0, ℝ))
    (a c : ℝ) (η : ℝ≥0) (n : ℕ) (r : Ω → ℝ≥0) (ω : Ω)
    (hs : r ω ≤ openIntervalWallClock l u a c η n ω) :
    boundedClosedExitTime
        (openIntervalWallCutoffSensor (fun ω => restartContinuous (l ω) (r ω))
          (fun ω => restartContinuous (u ω) (r ω)) a c η n)
        ((n+1 : ℝ≥0)-r ω) ω =
      openIntervalWallClock l u a c η n ω - r ω :=
  boundedClosedExitTime_timeShift (openIntervalWallCutoffSensor l u a c η n) (n+1 : ℝ≥0) (r ω) ω
    (openIntervalWallCutoffSensor_continuous l u a c η n ω) hs

end InterlacingDiffusions.Stochastic.ScalarStartLaw
