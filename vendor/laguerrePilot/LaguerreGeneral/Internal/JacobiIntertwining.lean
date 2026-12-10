module

public import LaguerreGeneral.Internal.GeneralSecondOrderIntertwining
import Mathlib.Tactic

public section

namespace LaguerreGeneral.Internal

set_option linter.unusedVariables false in
 
theorem jacobi_intertwining_symmetricPolynomial
    (n : ℕ) (hn : 0 < n) (β θ a b : ℝ)
    (hβ : 1 ≤ β) (hθ : θ = β / 2) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric)
    (x : Fin (n + 1) → ℝ)
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) (hxs : StrictMono x)
    : jacobiGeneratorExpr (n + 1) (a - 1) (b - 1) θ
        (dixonAndersonLinkExpr n θ (fun y => MvPolynomial.eval y p)) x =
      dixonAndersonLinkExpr n θ
        (jacobiGeneratorExpr n a b θ (fun y => MvPolynomial.eval y p)) x := by
  have hθpos : 0 < θ := by linarith only [hβ, hθ]
  exact jacobi_intertwining_symmetricPolynomial_of_pos n θ hθpos a b p hp x hxs

end LaguerreGeneral.Internal
