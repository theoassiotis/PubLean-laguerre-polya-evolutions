module

public import InterlacingDiffusions.Stochastic.OneWallClockExhaustion
public import InterlacingDiffusions.Stochastic.OneWallExistenceFamilyData
import Mathlib.Tactic

/-! Literal clock adapters for the constructed one-wall approximation family.
Actual geometric upper-hit tails remain an explicit input to the BC adapter. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace InterlacingDiffusions.Stochastic

/-- The actual auxiliary l+1 walls have gap exactly one on every sample. -/
theorem oneWallAuxUpper_gap {Ω : Type*} (l : Ω → C(ℝ≥0, ℝ)) (ω : Ω) (t : ℝ≥0) :
    oneWallAuxUpper l ω t - l ω t = 1 := by
  simp [oneWallAuxUpper]

/-- The literal one-wall norm clock exhausts every finite horizon pathwise.
This uses continuous walls only; no wall moment or initial norm bound. -/
theorem oneWallWallClock_eventually_covers {Ω : Type*}
    (l : Ω → C(ℝ≥0, ℝ)) (M : ℝ≥0) (ω : Ω) (T : ℝ≥0) :
    ∀ᶠ n : ℕ in atTop, T < oneWallWallClock l M n ω := by
  apply oneWallClock_eventually_covers_of_separated
  intro α t
  have h := oneWallAuxUpper_gap l α t
  linarith

/-- The actual family clocks exhaust all finite horizons on one common AE
event from their actual upper-hit geometric tail estimates. No monotonicity
of the family clocks is inferred or required. -/
theorem oneWallExistenceClock_ae_eventually_covers {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (D : ℕ → Ω → Reflection.GlobalData)
    (l : Ω → C(ℝ≥0, ℝ)) (M : ℝ≥0)
    (htail : ∀ k : ℕ, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      P {ω | oneWallUpperHitClock D M n ω ≤ (k : ℝ≥0)} ≤
        ENNReal.ofReal (C / (4 : ℝ)^n)) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∀ᶠ n : ℕ in atTop,
      T < oneWallExistenceClock D l M n ω := by
  filter_upwards [ae_eventually_clock_gt_of_real_geometric_tail P
    (oneWallUpperHitClock D M) htail] with ω hω T
  filter_upwards [oneWallWallClock_eventually_covers l M ω T, hω T] with n hn hη
  exact lt_min hn hη

end InterlacingDiffusions.Stochastic
