module

public import LaguerreGeneral.Imports
public import LaguerreGeneral.Definitions
public import LaguerreGeneral.Internal.LaguerreIntertwining

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace LaguerreGeneral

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
  exact LaguerreGeneral.Internal.laguerre_intertwining_symmetricPolynomial n hn β θ d hβ hθ hd p hp x hx0 hxs

end LaguerreGeneral
