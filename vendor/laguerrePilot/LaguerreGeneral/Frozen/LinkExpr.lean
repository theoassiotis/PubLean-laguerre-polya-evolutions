module

public import LaguerreGeneral.Imports
public import LaguerreGeneral.Frozen.MeasureExpr

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace LaguerreGeneral

noncomputable def dixonAndersonLinkExpr (n : ℕ) (θ : ℝ)
    (f : (Fin n → ℝ) → ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  ∫ y, f y ∂(dixonAndersonMeasureExpr n θ x)

end LaguerreGeneral
