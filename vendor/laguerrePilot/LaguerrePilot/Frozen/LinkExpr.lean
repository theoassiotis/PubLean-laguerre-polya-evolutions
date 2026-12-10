module

public import LaguerrePilot.Imports
public import LaguerrePilot.Frozen.AffineBetaMeasure

@[expose] public section

open MeasureTheory

namespace LaguerrePilot

noncomputable def linkExpr (θ : ℝ) (f : ℝ → ℝ) (x1 x2 : ℝ) : ℝ :=
  ∫ y, f y ∂(affineBetaMeasure θ x1 x2)

end LaguerrePilot
