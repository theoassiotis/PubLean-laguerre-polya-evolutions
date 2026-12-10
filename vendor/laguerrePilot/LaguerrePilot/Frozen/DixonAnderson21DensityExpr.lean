module

public import LaguerrePilot.Imports

@[expose] public section

open MeasureTheory

namespace LaguerrePilot

noncomputable def dixonAnderson21DensityExpr
    (θ x1 x2 y : ℝ) : ℝ :=
  (Real.Gamma (2 * θ) / Real.Gamma θ ^ (2 : ℕ)) *
    (x2 - x1) ^ (1 - 2 * θ) *
    |y - x1| ^ (θ - 1) * |y - x2| ^ (θ - 1)

end LaguerrePilot
