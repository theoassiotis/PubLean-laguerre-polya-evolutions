module

public import LaguerreGeneral.Definitions
import Mathlib.Tactic

public section

open MeasureTheory
open scoped BigOperators

namespace LaguerreGeneral.Internal

/-- Equation (19) for the literal n-coordinate differential expressions. -/
theorem laguerre_decomposition
    (n : ℕ) (d θ : ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    : laguerreGeneratorExpr n d θ f x =
      2 * b2Expr n θ f x + θ * d * b1Expr n f x := by
  have hinner (i : Fin n) :
      (∑ j ∈ Finset.univ.erase i, 2 * x i / (x i - x j)) =
      2 * ∑ j ∈ Finset.univ.erase i, x i / (x i - x j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hb2 : b2Expr n θ f x = ∑ i : Fin n,
      (x i * partialExpr n i (partialExpr n i f) x +
        2 * θ * ((∑ j ∈ Finset.univ.erase i, x i / (x i - x j)) *
          partialExpr n i f x)) := by
    unfold b2Expr
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [laguerreGeneratorExpr, hb2, b1Expr]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [hinner i]
  ring

end LaguerreGeneral.Internal
