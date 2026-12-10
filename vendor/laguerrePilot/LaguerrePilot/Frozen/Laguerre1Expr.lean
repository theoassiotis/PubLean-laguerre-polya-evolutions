module

public import LaguerrePilot.Imports

@[expose] public section

open MeasureTheory

namespace LaguerrePilot

noncomputable def laguerre1Expr
    (d θ : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  2 * y * deriv (deriv f) y + θ * d * deriv f y

end LaguerrePilot
