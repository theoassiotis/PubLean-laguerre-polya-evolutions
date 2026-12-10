module

public import LaguerrePilot.Imports

@[expose] public section

open MeasureTheory

namespace LaguerrePilot

noncomputable def affineBetaMeasure (θ x1 x2 : ℝ) : Measure ℝ :=
  Measure.map (fun u : ℝ => x1 + (x2 - x1) * u)
    (ProbabilityTheory.betaMeasure θ θ)

end LaguerrePilot
