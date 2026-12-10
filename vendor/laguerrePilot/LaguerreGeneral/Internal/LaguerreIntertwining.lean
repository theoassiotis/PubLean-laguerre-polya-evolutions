module

public import LaguerreGeneral.Internal.GeneralSecondOrderIntertwining
import Mathlib.Tactic

public section

namespace LaguerreGeneral.Internal

set_option linter.unusedVariables false in
 
theorem laguerre_intertwining_symmetricPolynomial
    (n : ℕ) (hn : 0 < n) (β θ d : ℝ)
    (hβ : 1 ≤ β) (hθ : θ = β / 2) (hd : 2 ≤ d)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric)
    (x : Fin (n + 1) → ℝ)
    (hx0 : ∀ i, 0 ≤ x i) (hxs : StrictMono x)
    : laguerreGeneratorExpr (n + 1) (d - 2) θ
        (dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y p)) x =
      dixonAndersonLinkExpr n θ
        (laguerreGeneratorExpr n d θ (fun y => MvPolynomial.eval y p)) x := by
  have hθpos : 0 < θ := by linarith only [hβ, hθ]
  exact laguerre_intertwining_symmetricPolynomial_of_pos n θ hθpos d p hp x hxs

end LaguerreGeneral.Internal
