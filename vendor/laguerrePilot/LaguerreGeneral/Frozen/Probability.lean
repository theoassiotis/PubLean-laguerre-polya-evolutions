module

public import LaguerreGeneral.Imports
public import LaguerreGeneral.Definitions
public import LaguerreGeneral.Internal.Probability

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace LaguerreGeneral

theorem dixonAnderson_probability
    (n : ℕ) (hn : 0 < n) (β θ : ℝ)
    (hβ : 1 ≤ β) (hθ : θ = β / 2)
    (x : Fin (n + 1) → ℝ)
    (hx0 : ∀ i, 0 ≤ x i) (hxs : StrictMono x)
    : IsProbabilityMeasure (dixonAndersonMeasureExpr n θ x) := by
  exact LaguerreGeneral.Internal.dixonAnderson_probability n hn β θ hβ hθ x hx0 hxs

end LaguerreGeneral
