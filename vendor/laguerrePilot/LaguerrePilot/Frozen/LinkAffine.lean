module

public import LaguerrePilot.Imports
public import LaguerrePilot.Frozen.Affine
public import LaguerrePilot.Frozen.LinkExpr
public import LaguerrePilot.Internal.LinkAffine

@[expose] public section

open MeasureTheory

namespace LaguerrePilot

theorem linkExpr_affine
    (β θ c0 c1 x1 x2 : ℝ)
    (hβ : 1 ≤ β) (hθ : θ = β / 2)
    : linkExpr θ (affine c0 c1) x1 x2 =
      c0 + c1 * ((x1 + x2) / 2) := by
  exact LaguerrePilot.Internal.linkExpr_affine β θ c0 c1 x1 x2 hβ hθ

end LaguerrePilot
