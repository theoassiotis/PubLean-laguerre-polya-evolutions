module

public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic

/-! Countable approximations of an arbitrary real initial state. -/

@[expose] public section
noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

def roundedStartIndex (n : ℕ) (x : ℝ) : ℤ := ⌊(n + 1 : ℝ) * x⌋

def roundedStartValue (n : ℕ) (j : ℤ) : ℝ := (j : ℝ) / (n + 1 : ℝ)

theorem measurable_roundedStartIndex (n : ℕ) : Measurable (roundedStartIndex n) :=
  Int.measurable_floor.comp (measurable_const.mul measurable_id)

theorem measurable_roundedStartValue (n : ℕ) : Measurable (roundedStartValue n) :=
  measurable_of_countable _

theorem abs_sub_roundedStartValue_le (n : ℕ) (x : ℝ) :
    |x - roundedStartValue n (roundedStartIndex n x)| ≤ 1 / (n + 1 : ℝ) := by
  have hp : 0 < (n + 1 : ℝ) := by positivity
  have hl := Int.floor_le ((n + 1 : ℝ) * x)
  have hu := Int.lt_floor_add_one ((n + 1 : ℝ) * x)
  have hn : roundedStartValue n (roundedStartIndex n x) ≤ x := by
    exact (div_le_iff₀ hp).mpr (by simpa [roundedStartIndex,mul_comm] using hl)
  rw [abs_of_nonneg (sub_nonneg.mpr hn)]
  dsimp [roundedStartValue,roundedStartIndex]
  apply (le_div_iff₀ hp).mpr
  rw [sub_mul, div_mul_cancel₀ _ hp.ne']
  linarith [show x * (n + 1 : ℝ) = (n + 1 : ℝ) * x by ring]

theorem roundedStartValue_tendsto (x : ℝ) :
    Tendsto (fun n => roundedStartValue n (roundedStartIndex n x)) atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => dist_nonneg)
  intro n
  change dist (roundedStartValue n (roundedStartIndex n x)) x ≤ 1 / (n + 1 : ℝ)
  rw [dist_comm,Real.dist_eq]
  exact abs_sub_roundedStartValue_le n x

end InterlacingDiffusions.Stochastic.ScalarStartLaw
