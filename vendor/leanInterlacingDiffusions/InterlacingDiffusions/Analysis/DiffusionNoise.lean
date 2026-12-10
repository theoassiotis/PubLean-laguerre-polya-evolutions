module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! The paper's (YW) modulus is stated for sqrt(a); the SDE uses sqrt(2a).
This algebraic adapter retains the factor two in the quadratic estimate. -/

@[expose] public section
noncomputable section
namespace InterlacingDiffusions

/-- Exact difference identity for the actual SDE noise coefficient. -/
theorem sqrt_two_mul_diff_sq (u v : ℝ) :
    (Real.sqrt (2 * u) - Real.sqrt (2 * v)) ^ 2 =
      2 * (Real.sqrt u - Real.sqrt v) ^ 2 := by
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← mul_sub, mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- A modulus for sqrt(a) gives twice that modulus for sqrt(2a). -/
theorem diffusionNoise_modulus (a ρ : ℝ → ℝ) (x y : ℝ)
    (h : |Real.sqrt (a x) - Real.sqrt (a y)| ^ 2 ≤ ρ |x - y|) :
    |Real.sqrt (2 * a x) - Real.sqrt (2 * a y)| ^ 2 ≤ 2 * ρ |x - y| := by
  rw [sq_abs, sqrt_two_mul_diff_sq]
  rw [sq_abs] at h
  exact mul_le_mul_of_nonneg_left h (by norm_num)

end InterlacingDiffusions
