module

public import LaguerreGeneral.Imports
public import LaguerreGeneral.Definitions
public import LaguerreGeneral.Internal.PolynomialIntegrable

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace LaguerreGeneral

theorem dixonAnderson_polynomial_integrable
    (n : ℕ) (hn : 0 < n) (β θ : ℝ)
    (hβ : 1 ≤ β) (hθ : θ = β / 2)
    (p : MvPolynomial (Fin n) ℝ)
    (x : Fin (n + 1) → ℝ)
    (hx0 : ∀ i, 0 ≤ x i) (hxs : StrictMono x)
    : Integrable (fun y => MvPolynomial.eval y p)
      (dixonAndersonMeasureExpr n θ x) := by
  exact LaguerreGeneral.Internal.dixonAnderson_polynomial_integrable n hn β θ hβ hθ p x hx0 hxs

end LaguerreGeneral
