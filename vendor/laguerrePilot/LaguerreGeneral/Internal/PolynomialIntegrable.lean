module

public import LaguerreGeneral.Internal.KernelIntegrability

public section

open MeasureTheory

namespace LaguerreGeneral.Internal

set_option linter.unusedVariables false in
/-- Every polynomial is integrable for the general source kernel, independently of mass-one. -/
theorem dixonAnderson_polynomial_integrable
    (n : ℕ) (hn : 0 < n) (β θ : ℝ)
    (hβ : 1 ≤ β) (hθ : θ = β / 2)
    (p : MvPolynomial (Fin n) ℝ)
    (x : Fin (n + 1) → ℝ)
    (hx0 : ∀ i, 0 ≤ x i) (hxs : StrictMono x)
    : Integrable (fun y => MvPolynomial.eval y p)
      (dixonAndersonMeasureExpr n θ x) := by
  let := dixonAnderson_finite n β θ hβ hθ x hx0 hxs
  exact polynomial_integrable_of_finite n θ x p

end LaguerreGeneral.Internal
