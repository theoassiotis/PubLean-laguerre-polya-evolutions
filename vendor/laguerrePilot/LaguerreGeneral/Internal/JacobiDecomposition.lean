module

public import LaguerreGeneral.Definitions
import Mathlib.Tactic

public section

open MeasureTheory
open scoped BigOperators

namespace LaguerreGeneral.Internal

/-- Equation (20), with the full drift and diffusion terms retained. -/
theorem jacobi_decomposition
    (n : ℕ) (a b θ : ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    : jacobiGeneratorExpr n a b θ f x =
      2 * b2Expr n θ f x - 2 * jackDifferentialExpr n θ f x +
        2 * θ * a * b1Expr n f x - 2 * θ * (a + b) * b3Expr n f x := by
  have hinner (i : Fin n) :
      (∑ j ∈ Finset.univ.erase i, 2 * x i * (1 - x i) / (x i - x j)) =
      2 * (∑ j ∈ Finset.univ.erase i, x i / (x i - x j)) -
      2 * (∑ j ∈ Finset.univ.erase i, (x i) ^ (2 : ℕ) / (x i - x j)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hb2 : b2Expr n θ f x = ∑ i : Fin n,
      (x i * partialExpr n i (partialExpr n i f) x +
        2 * θ * ((∑ j ∈ Finset.univ.erase i, x i / (x i - x j)) *
          partialExpr n i f x)) := by
    unfold b2Expr
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  have hD : jackDifferentialExpr n θ f x = ∑ i : Fin n,
      ((x i) ^ (2 : ℕ) * partialExpr n i (partialExpr n i f) x +
        2 * θ * ((∑ j ∈ Finset.univ.erase i, (x i) ^ (2 : ℕ) / (x i - x j)) *
          partialExpr n i f x)) := by
    unfold jackDifferentialExpr
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [jacobiGeneratorExpr, hb2, hD, b1Expr, b3Expr]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [hinner i]
  ring

end LaguerreGeneral.Internal
