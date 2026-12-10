module

public import LaguerrePilot.Imports

@[expose] public section

open MeasureTheory

namespace LaguerrePilot

noncomputable def laguerre2Expr
    (d θ : ℝ) (g : ℝ → ℝ → ℝ) (x1 x2 : ℝ) : ℝ :=
  2 * x1 * deriv (deriv (fun z => g z x2)) x1 +
  2 * x2 * deriv (deriv (fun z => g x1 z)) x2 +
  2 * θ * (d / 2 + 2 * x1 / (x1 - x2)) *
    deriv (fun z => g z x2) x1 +
  2 * θ * (d / 2 + 2 * x2 / (x2 - x1)) *
    deriv (fun z => g x1 z) x2

end LaguerrePilot
