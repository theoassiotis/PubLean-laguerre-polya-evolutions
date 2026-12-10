module
public import InterlacingDiffusions.Stochastic.StoppedInterlacingWalls

/-! Nontriviality of the actual capped live gap prefix. This is a deterministic
pathwise statement. A combined observation cutoff may still be zero if its
physical-time or radius cutoff is zero. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- A continuous sensor strictly inside its domain cannot exit immediately. -/
theorem boundedClosedExitTime_pos_of_positive_initial {Ω : Type*}
    (f : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω)
    (hc : Continuous (fun t => f t ω)) (h0 : 0 < f 0 ω) (hT : 0 < T) :
    0 < boundedClosedExitTime f T ω := by
  by_contra h
  have heq : boundedClosedExitTime f T ω = 0 := le_antisymm (le_of_not_gt h) zero_le
  have ht : boundedClosedExitTime f T ω < T := by simpa only [heq] using hT
  have hc0 := boundedClosedExitTime_touch f T ω hc ht
  rw [heq] at hc0
  exact (not_le_of_gt h0) hc0

/-- The stopped-wall construction retains a positive reflection prefix whenever
its deterministic cap is positive. This includes the one-coordinate level. -/
theorem interlacingGapExit_pos {Ω : Type*} {n : ℕ} (δ : ℝ) (hδ : 0 < δ)
    (Y : ℝ≥0 → Ω → Fin (n + 1) → ℝ) (hYc : ∀ ω, Continuous (fun t => Y t ω))
    (hinit : ∀ ω (i : Fin n), 2 * δ ≤ Y 0 ω i.succ - Y 0 ω i.castSucc)
    (T : ℝ≥0) (hT : 0 < T) (ω : Ω) : 0 < interlacingGapExit δ Y T ω := by
  apply boundedClosedExitTime_pos_of_positive_initial (interlacingGapSensor δ Y) T ω
    (continuous_const.sub ((adjacentGapControl_continuous δ).comp (hYc ω)))
    (hT := hT)
  have hcontrol := (adjacentGapControl_properties δ hδ (Y 0 ω)).2.1 (hinit ω)
  change (0 : ℝ) < 1 - adjacentGapControl δ (Y 0 ω)
  rw [hcontrol]
  norm_num

end InterlacingDiffusions.Stochastic
