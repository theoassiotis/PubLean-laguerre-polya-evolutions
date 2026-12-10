module

public import LaguerreGeneral.Imports
public import LaguerreGeneral.Definitions
public import LaguerreGeneral.Internal.JacobiIntertwining

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace LaguerreGeneral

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
  exact LaguerreGeneral.Internal.jacobi_intertwining_symmetricPolynomial n hn β θ a b hβ hθ ha hb p hp x hx0 hx1 hxs

end LaguerreGeneral
