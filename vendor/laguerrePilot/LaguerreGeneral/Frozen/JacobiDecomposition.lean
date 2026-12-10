module

public import LaguerreGeneral.Imports
public import LaguerreGeneral.Definitions
public import LaguerreGeneral.Internal.JacobiDecomposition

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace LaguerreGeneral

theorem jacobi_decomposition
    (n : ℕ) (a b θ : ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    : jacobiGeneratorExpr n a b θ f x =
      2 * b2Expr n θ f x - 2 * jackDifferentialExpr n θ f x +
        2 * θ * a * b1Expr n f x - 2 * θ * (a + b) * b3Expr n f x := by
  exact LaguerreGeneral.Internal.jacobi_decomposition n a b θ f x

end LaguerreGeneral
