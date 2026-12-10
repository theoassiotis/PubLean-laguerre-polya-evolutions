module

public import LaguerreGeneral.Imports
public import LaguerreGeneral.Definitions
public import LaguerreGeneral.Internal.LaguerreDecomposition

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace LaguerreGeneral

theorem laguerre_decomposition
    (n : ℕ) (d θ : ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    : laguerreGeneratorExpr n d θ f x =
      2 * b2Expr n θ f x + θ * d * b1Expr n f x := by
  exact LaguerreGeneral.Internal.laguerre_decomposition n d θ f x

end LaguerreGeneral
