module

public import InterlacingDiffusions.Stochastic.YamadaWatanabeOneWall
import Mathlib.Tactic

/-! Exact order identity for literal raw bounded closed-exit clocks. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

/-- Taking the minimum of the actual sensors and horizons takes exactly the
minimum of their literal closed exits. No path regularity is needed. -/
theorem boundedClosedExitTime_min_sensor_horizon {Ω : Type*}
    (q r : ℝ≥0 → Ω → ℝ) (T U : ℝ≥0) (ω : Ω) :
    boundedClosedExitTime (fun t ω => min (q t ω) (r t ω)) (min T U) ω =
      min (boundedClosedExitTime q T ω) (boundedClosedExitTime r U ω) := by
  apply le_antisymm
  · apply le_min
    · exact (yw_closed_exit_antitone_sensor _ q (min T U) ω (fun t => min_le_left _ _)).trans
        (boundedClosedExitTime_mono q (min T U) T (min_le_left _ _) ω)
    · exact (yw_closed_exit_antitone_sensor _ r (min T U) ω (fun t => min_le_right _ _)).trans
        (boundedClosedExitTime_mono r (min T U) U (min_le_right _ _) ω)
  · apply le_csInf ⟨min T U, Or.inr (mem_singleton _)⟩
    intro s hs
    rcases hs with ⟨hsT, hzero⟩ | hs
    · rcases min_le_iff.mp hzero with hq | hr
      · exact (min_le_left _ _).trans
          (csInf_le ⟨0, fun _ _ => bot_le⟩ (Or.inl ⟨hsT.trans (min_le_left _ _), hq⟩))
      · exact (min_le_right _ _).trans
          (csInf_le ⟨0, fun _ _ => bot_le⟩ (Or.inl ⟨hsT.trans (min_le_right _ _), hr⟩))
    · rw [mem_singleton_iff.mp hs]
      exact min_le_min (boundedClosedExitTime_le q T ω) (boundedClosedExitTime_le r U ω)

end InterlacingDiffusions.Stochastic
