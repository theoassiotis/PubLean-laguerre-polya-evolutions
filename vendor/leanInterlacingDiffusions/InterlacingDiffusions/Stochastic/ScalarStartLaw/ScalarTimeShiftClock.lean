module

public import InterlacingDiffusions.Analysis.ScalarDiffusionStopped
public import LaguerreEvolution.Internal.ClosedExitClockControl

/-! A deterministic restart on a surviving path restarts the literal
capped closed-exit clock with the remaining time cap. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped NNReal Topology
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- Shifting a continuous observation through its original exit gives
exactly the original exit time minus the elapsed time. -/
theorem boundedClosedExitTime_timeShift {Ω : Type*} (f : ℝ≥0 → Ω → ℝ)
    (T s : ℝ≥0) (ω : Ω) (hc : Continuous (fun t => f t ω))
    (hs : s ≤ boundedClosedExitTime f T ω) :
    boundedClosedExitTime (fun t ω => f (s+t) ω) (T-s) ω =
      boundedClosedExitTime f T ω-s := by
  let τ := boundedClosedExitTime f T ω
  let ρ := boundedClosedExitTime (fun t ω => f (s+t) ω) (T-s) ω
  have hτT : τ ≤ T := boundedClosedExitTime_le _ _ _
  have hρT : ρ ≤ T-s := boundedClosedExitTime_le _ _ _
  have hrem : τ-s ≤ T-s := tsub_le_tsub_right hτT s
  change ρ = τ-s
  apply le_antisymm
  · by_cases hcap : τ = T
    · rw [hcap]; exact hρT
    · have hhit := boundedClosedExitTime_touch f T ω hc (lt_of_le_of_ne hτT hcap)
      change f τ ω ≤ 0 at hhit
      apply csInf_le (show BddBelow _ from ⟨0,fun _ _ => bot_le⟩)
      left
      refine ⟨hrem,?_⟩
      change f (s+(τ-s)) ω ≤ 0
      rwa [add_tsub_cancel_of_le (show s ≤ τ from hs)]
  · by_contra! hlt
    have hhit := boundedClosedExitTime_touch (fun t ω => f (s+t) ω) (T-s) ω
      (hc.comp (continuous_const.add continuous_id)) (hlt.trans_le hrem)
    have hbefore := boundedClosedExitTime_before f T ω (s+ρ)
      ((lt_tsub_iff_left_of_le hs).mp hlt)
    exact hbefore.not_ge hhit

/-- Actual scalar interior exits satisfy the same pathwise clock identity. -/
theorem scalarInteriorExit_timeShift {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    (l u : ℝ) (T s : ℝ≥0) (ω : Ω) (hc : Continuous (fun t => X t ω))
    (hs : s ≤ scalarInteriorExit X l u T ω) :
    scalarInteriorExit (fun t ω => X (s+t) ω) l u (T-s) ω =
      scalarInteriorExit X l u T ω-s :=
  boundedClosedExitTime_timeShift (scalarInteriorSensor X l u) T s ω
    (scalarInteriorSensor_continuous X l u ω hc) hs

/-- Strict survival through two elapsed intervals factors through survival
to the shift and the actual killed event of the shifted path. -/
theorem scalarInteriorExit_survives_timeShift_iff {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    (l u : ℝ) (T s t : ℝ≥0) (ω : Ω) (hc : Continuous (fun r => X r ω)) :
    s+t < scalarInteriorExit X l u T ω ↔
      s < scalarInteriorExit X l u T ω ∧
        t < scalarInteriorExit (fun r ω => X (s+r) ω) l u (T-s) ω := by
  constructor
  · intro h
    have hs := (le_add_of_nonneg_right t.coe_nonneg : s ≤ s+t).trans_lt h
    exact ⟨hs,by rwa [scalarInteriorExit_timeShift X l u T s ω hc hs.le,
      lt_tsub_iff_left_of_le hs.le]⟩
  · rintro ⟨hs,ht⟩
    rwa [scalarInteriorExit_timeShift X l u T s ω hc hs.le,
      lt_tsub_iff_left_of_le hs.le] at ht

end InterlacingDiffusions.Stochastic.ScalarStartLaw
