import ISDE.Intertwiners.HuaPickrellClassicalJacobi
import ISDE.Intertwiners.HuaPickrellJacobiEndpoint
import ISDE.Intertwiners.HuaPickrellJacobiNormalization

/-! Endpoint estimates for the actual classical Jacobi polynomials.
The finite series gives the polynomial values in an inverse-degree
window. The adjacent Jacobi family gives the first derivatives. -/

noncomputable section

open Polynomial
open scoped BigOperators

namespace ISDE

/-- The exact terminating hypergeometric expansion (Szegő 4.21.2). -/
theorem classicalJacobi_eval_eq_endpointSeries (α β : ℝ) (n : ℕ) (x : ℝ) :
    (classicalJacobi α β n).eval x =
      jacobiEndpointFactor α n * jacobiEndpointSeries α β n ((1 - x) / 2) :=
  classicalJacobi_eval_ascPochhammer α β n x

theorem classicalJacobi_rightEndpointSeries (α β : ℝ) (hα : -1 < α) (hβ : -1 < β) :
    JacobiRightEndpointSeries α β (classicalJacobi α β) := by
  intro n θ
  rw [classicalJacobi_eval_reflect α β n hα hβ, classicalJacobi_eval_eq_endpointSeries,
    jacobiEndpointFactor]

theorem orthonormalClassicalJacobi_satisfiesJacobiDifferentialEquation
    (α β : ℝ) (n : ℕ) (hα : -1 < α) :
    SatisfiesJacobiDifferentialEquation n α β (orthonormalClassicalJacobi α β n) :=
  orthonormalClassicalJacobi_differential α β n hα

theorem classicalJacobi_adjacent_derivative_eval (α β : ℝ) (hα : -1 < α)
    (n : ℕ) (hn : 0 < n) (x : ℝ) :
    (classicalJacobi α β n).derivative.eval x =
      (((n : ℝ) + α + β + 1) / 2) * (classicalJacobi (α + 1) (β + 1) (n - 1)).eval x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [classicalJacobi_derivative_succ α β m hα, eval_C_mul, Nat.succ_sub_one,
    Nat.cast_succ]
  ring

/-- Classical Jacobi polynomial values in the left angular endpoint window. -/
theorem exists_classicalJacobi_eval_leftWindow_bound (α β : ℝ) (hα : -1 < α)
    (r : ℝ) (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 0 < n → ∀ θ : ℝ, |θ| ≤ r / (n : ℝ) →
      |(classicalJacobi α β n).eval (Real.cos θ)| ≤ C * (n : ℝ) ^ α := by
  obtain ⟨C, hC, h⟩ := abs_jacobiFiniteEndpointExpression_le_rpow α β hα r hr
  refine ⟨C, hC, fun n hn θ hθ => ?_⟩
  rw [classicalJacobi_eval_eq_endpointSeries, jacobiEndpointFactor]
  exact h n hn θ hθ

/-- The exact normalization converts endpoint orders by a factor of square-root degree. -/
theorem exists_classicalJacobiSqNorm_invSqrt_le (α β : ℝ) (hα : -1 < α) (hβ : -1 < β) :
    ∃ C > 0, ∀ n : ℕ, 0 < n →
      (Real.sqrt (classicalJacobiSqNorm α β n))⁻¹ ≤ C * Real.sqrt (n : ℝ) := by
  obtain ⟨C, hC, h⟩ := exists_classicalJacobiGammaSqNorm_invSqrt_le α β hα hβ
  refine ⟨C, hC, fun n hn => ?_⟩
  rw [classicalJacobiSqNorm_eq_gamma α β n hα hβ hn]
  exact h n hn

private theorem mul_invSqrt_classicalJacobiSqNorm_abs_le {α β A C e : ℝ} {n : ℕ}
    {z : ℝ} (hn : 0 < n)
    (hNorm : (Real.sqrt (classicalJacobiSqNorm α β n))⁻¹ ≤ A * Real.sqrt (n : ℝ))
    (hz : |z| ≤ C * (n : ℝ) ^ e) :
    |(Real.sqrt (classicalJacobiSqNorm α β n))⁻¹ * z| ≤ (A * C) * (n : ℝ) ^ (e + 1 / 2) := by
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hInv : 0 ≤ (Real.sqrt (classicalJacobiSqNorm α β n))⁻¹ := by positivity
  rw [abs_mul, abs_of_nonneg hInv]
  calc
    _ ≤ (A * Real.sqrt (n : ℝ)) * (C * (n : ℝ) ^ e) :=
      mul_le_mul hNorm hz (abs_nonneg _) (hInv.trans hNorm)
    _ = (A * C) * ((n : ℝ) ^ e * Real.sqrt (n : ℝ)) := by ring
    _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hN]

/-- The normalized left endpoint estimate in the full inverse-degree window. -/
theorem exists_orthonormalClassicalJacobi_eval_leftWindow_bound (α β : ℝ)
    (hα : -1 < α) (hβ : -1 < β) (r : ℝ) (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 0 < n → ∀ θ : ℝ, |θ| ≤ r / (n : ℝ) →
      |(orthonormalClassicalJacobi α β n).eval (Real.cos θ)| ≤ C * (n : ℝ) ^ (α + 1 / 2) := by
  obtain ⟨A, hA, hNorm⟩ := exists_classicalJacobiSqNorm_invSqrt_le α β hα hβ
  obtain ⟨C, hC, h⟩ := exists_classicalJacobi_eval_leftWindow_bound α β hα r hr
  refine ⟨A * C, mul_nonneg hA.le hC, fun n hn θ hθ => ?_⟩
  rw [orthonormalClassicalJacobi, eval_C_mul]
  exact mul_invSqrt_classicalJacobiSqNorm_abs_le hn (hNorm n hn) (h n hn θ hθ)

/-- Reflection gives the normalized estimate in the right endpoint window. -/
theorem exists_orthonormalClassicalJacobi_eval_rightWindow_bound (α β : ℝ)
    (hα : -1 < α) (hβ : -1 < β) (r : ℝ) (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 0 < n → ∀ θ : ℝ, |θ| ≤ r / (n : ℝ) →
      |(orthonormalClassicalJacobi α β n).eval (-Real.cos θ)| ≤ C * (n : ℝ) ^ (β + 1 / 2) := by
  obtain ⟨C, hC, h⟩ := exists_orthonormalClassicalJacobi_eval_leftWindow_bound β α hβ hα r hr
  refine ⟨C, hC, fun n hn θ hθ => ?_⟩
  rw [orthonormalClassicalJacobi_eval_reflect α β n hα hβ, abs_mul, abs_pow, abs_neg,
    abs_one, one_pow, one_mul]
  exact h n hn θ hθ

/-- The normalized derivative estimate in the right endpoint window, obtained from the
terminating series for degree `n-1` with both Jacobi parameters increased by one. -/
theorem exists_orthonormalClassicalJacobi_derivative_rightWindow_bound (α β : ℝ)
    (hα : -1 < α) (hβ : -1 < β) (r : ℝ) (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 2 ≤ n → ∀ θ : ℝ, |θ| ≤ r / (n : ℝ) →
      |(orthonormalClassicalJacobi α β n).derivative.eval (-Real.cos θ)| ≤
        C * (n : ℝ) ^ (β + 1 / 2 + 2) := by
  obtain ⟨A, hA, hNorm⟩ := exists_classicalJacobiSqNorm_invSqrt_le α β hα hβ
  obtain ⟨C, hC, h⟩ := abs_jacobiRightEndpoint_derivative_le_rpow α β hβ
    (classicalJacobi α β) (classicalJacobi (α + 1) (β + 1))
    (classicalJacobi_rightEndpointSeries (α + 1) (β + 1) (by linarith) (by linarith))
    (classicalJacobi_adjacent_derivative_eval α β hα) r hr
  refine ⟨A * C, mul_nonneg hA.le hC, fun n hn θ hθ => ?_⟩
  rw [orthonormalClassicalJacobi, derivative_C_mul, eval_C_mul]
  rw [show β + 1 / 2 + 2 = (β + 2) + 1 / 2 by ring]
  exact mul_invSqrt_classicalJacobiSqNorm_abs_le (by omega) (hNorm n (by omega)) (h n hn θ hθ)

theorem exists_orthonormalClassicalJacobi_derivative_leftWindow_bound (α β : ℝ)
    (hα : -1 < α) (hβ : -1 < β) (r : ℝ) (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 2 ≤ n → ∀ θ : ℝ, |θ| ≤ r / (n : ℝ) →
      |(orthonormalClassicalJacobi α β n).derivative.eval (Real.cos θ)| ≤
        C * (n : ℝ) ^ (α + 1 / 2 + 2) := by
  obtain ⟨C, hC, h⟩ := exists_orthonormalClassicalJacobi_derivative_rightWindow_bound β α hβ hα r hr
  refine ⟨C, hC, fun n hn θ hθ => ?_⟩
  have hR := orthonormalClassicalJacobi_derivative_eval_reflect α β n hα hβ (-Real.cos θ)
  rw [neg_neg] at hR
  rw [hR, abs_mul, abs_neg, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact h n hn θ hθ

/-- Normalized value and slope orders at both exact Sonin anchor angles. -/
theorem exists_orthonormalClassicalJacobiEndpoint_bounds (α β : ℝ) (hα : -1 < α)
    (hβ : -1 < β) (r : ℝ) (hr : 0 ≤ r) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ (n : ℕ), 2 ≤ n → ∀ side : Bool,
      let θ := if side then Real.pi - r / (n : ℝ) else r / (n : ℝ)
      let e := (if side then β else α) + 1 / 2
      |(orthonormalClassicalJacobi α β n).eval (Real.cos θ)| ≤ A * (n : ℝ) ^ e ∧
      |(orthonormalClassicalJacobi α β n).derivative.eval (Real.cos θ)| ≤ B * (n : ℝ) ^ (e + 2) := by
  obtain ⟨A₁, hA₁, hVal₁⟩ := exists_orthonormalClassicalJacobi_eval_leftWindow_bound α β hα hβ r hr
  obtain ⟨A₂, hA₂, hVal₂⟩ := exists_orthonormalClassicalJacobi_eval_rightWindow_bound α β hα hβ r hr
  obtain ⟨B₁, hB₁, hDer₁⟩ := exists_orthonormalClassicalJacobi_derivative_leftWindow_bound α β hα hβ r hr
  obtain ⟨B₂, hB₂, hDer₂⟩ := exists_orthonormalClassicalJacobi_derivative_rightWindow_bound α β hα hβ r hr
  refine ⟨max A₁ A₂, max B₁ B₂, hA₁.trans (le_max_left _ _), hB₁.trans (le_max_left _ _),
    fun n hn side => ?_⟩
  have ht : |r / (n : ℝ)| ≤ r / (n : ℝ) := by rw [abs_of_nonneg (by positivity)]
  cases side
  · exact ⟨(hVal₁ n (by omega) _ ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
      (hDer₁ n hn _ ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  · dsimp
    rw [Real.cos_pi_sub]
    exact ⟨(hVal₂ n (by omega) _ ht).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)),
      (hDer₂ n hn _ ht).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

end ISDE
