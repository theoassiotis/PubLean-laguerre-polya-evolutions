module

public import LaguerrePilot.Imports
public import LaguerrePilot.Frozen.Affine
public import LaguerrePilot.Frozen.LinkExpr
public import LaguerrePilot.Frozen.Laguerre1Expr
public import LaguerrePilot.Frozen.Laguerre2Expr
public import LaguerrePilot.Internal.Intertwining

@[expose] public section

open MeasureTheory

namespace LaguerrePilot

theorem laguerre_intertwining_affine
    (β θ d c0 c1 x1 x2 : ℝ)
    (hβ : 1 ≤ β) (hθ : θ = β / 2) (hd : 2 ≤ d)
    (hx1 : 0 ≤ x1) (hx12 : x1 < x2)
    : (laguerre2Expr (d - 2) θ (linkExpr θ (affine c0 c1)) x1 x2 =
        linkExpr θ (laguerre1Expr d θ (affine c0 c1)) x1 x2) ∧
      (laguerre2Expr (d - 2) θ (linkExpr θ (affine c0 c1)) x1 x2 =
        c1 * θ * d) ∧
      (linkExpr θ (laguerre1Expr d θ (affine c0 c1)) x1 x2 =
        c1 * θ * d) := by
  exact LaguerrePilot.Internal.laguerre_intertwining_affine β θ d c0 c1 x1 x2 hβ hθ hd hx1 hx12

end LaguerrePilot
