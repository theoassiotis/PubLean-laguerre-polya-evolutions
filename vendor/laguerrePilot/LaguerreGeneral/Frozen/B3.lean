module

public import LaguerreGeneral.Imports
public import LaguerreGeneral.Frozen.Partial

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace LaguerreGeneral

noncomputable def b3Expr (n : ℕ)
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * partialExpr n i f x

end LaguerreGeneral
