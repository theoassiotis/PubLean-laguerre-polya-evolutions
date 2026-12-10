module

public import LaguerrePilot.Imports

@[expose] public section

open MeasureTheory

namespace LaguerrePilot

def affine (c0 c1 : ℝ) (y : ℝ) : ℝ :=
  c0 + c1 * y

end LaguerrePilot
