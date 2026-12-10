module

public import InterlacingDiffusions.Analysis.DiffusionCoefficientApproximation
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Actual sequences of bounded Lipschitz coefficient approximations. The
uniform global bound is independent of the approximation index. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology NNReal
namespace InterlacingDiffusions.Analysis

/-- An arbitrary prescribed bounded positive error schedule is realizable by
actual globally bounded Lipschitz coefficients on a compact state interval.
The bounds are derived from the coefficient's actual compact supremum. -/
theorem exists_bounded_lipschitz_approximation_schedule_Icc
    (σ : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) (hσ : ContinuousOn σ (Icc a b))
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (E : ℝ≥0) (hE : ∀ n, ε n ≤ (E : ℝ)) :
    ∃ C : ℝ≥0, ∃ f : ℕ → ℝ → ℝ, ∃ L : ℕ → ℝ≥0,
      (∀ n, LipschitzWith (L n) (f n)) ∧
      (∀ n x, ‖f n x‖ ≤ (C : ℝ)) ∧
      (∀ n, ∀ x ∈ Icc a b, ‖f n x - σ x‖ ≤ ε n) := by
  obtain ⟨M, hM, happ⟩ :=
    exists_bounded_lipschitz_approximation_Icc_of_continuousOn σ a b hab hσ
  choose f L hL herror hbound using fun n => happ (ε n) (hε n)
  refine ⟨M + E, f, L, hL, fun n x => ?_, herror⟩
  exact (hbound n x).trans (by simpa only [NNReal.coe_add] using add_le_add (le_refl (M : ℝ)) (hE n))

/-- A concrete positive error schedule tending to zero. -/
def coefficientApproximationScale (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

lemma coefficientApproximationScale_pos (n : ℕ) : 0 < coefficientApproximationScale n := by
  dsimp [coefficientApproximationScale]
  positivity

lemma coefficientApproximationScale_le_one (n : ℕ) : coefficientApproximationScale n ≤ 1 := by
  rw [coefficientApproximationScale, div_le_one (by positivity : 0 < (n + 1 : ℝ))]
  linarith [Nat.cast_nonneg (α := ℝ) n]

lemma coefficientApproximationScale_tendsto :
    Tendsto coefficientApproximationScale atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- A checked approximation sequence with common global cap and the literal
uniform compact error1/(n+1). -/
theorem exists_bounded_lipschitz_approximation_sequence_Icc
    (σ : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) (hσ : ContinuousOn σ (Icc a b)) :
    ∃ C : ℝ≥0, ∃ f : ℕ → ℝ → ℝ, ∃ L : ℕ → ℝ≥0,
      (∀ n, LipschitzWith (L n) (f n)) ∧
      (∀ n x, ‖f n x‖ ≤ (C : ℝ)) ∧
      (∀ n, ∀ x ∈ Icc a b, ‖f n x - σ x‖ ≤ 1 / (n + 1 : ℝ)) :=
  exists_bounded_lipschitz_approximation_schedule_Icc σ a b hab hσ
    coefficientApproximationScale coefficientApproximationScale_pos 1 coefficientApproximationScale_le_one

end InterlacingDiffusions.Analysis
