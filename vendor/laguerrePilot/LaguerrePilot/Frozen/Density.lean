module

public import LaguerrePilot.Imports
public import LaguerrePilot.Frozen.AffineBetaMeasure
public import LaguerrePilot.Frozen.DixonAnderson21DensityExpr
public import LaguerrePilot.Internal.Density

@[expose] public section

open MeasureTheory

namespace LaguerrePilot

theorem affineBetaMeasure_eq_dixonAnderson21
    (β θ x1 x2 : ℝ)
    (hβ : 1 ≤ β) (hθ : θ = β / 2)
    (hx1 : 0 ≤ x1) (hx12 : x1 < x2)
    : affineBetaMeasure θ x1 x2 =
      (volume.restrict (Set.Ioo x1 x2)).withDensity
        (fun y => ENNReal.ofReal
          (dixonAnderson21DensityExpr θ x1 x2 y)) := by
  exact LaguerrePilot.Internal.affineBetaMeasure_eq_dixonAnderson21 β θ x1 x2 hβ hθ hx1 hx12

end LaguerrePilot
