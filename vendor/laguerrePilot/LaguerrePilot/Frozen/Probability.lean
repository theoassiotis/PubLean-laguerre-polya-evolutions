module

public import LaguerrePilot.Imports
public import LaguerrePilot.Frozen.AffineBetaMeasure
public import LaguerrePilot.Internal.Probability

@[expose] public section

open MeasureTheory

namespace LaguerrePilot

theorem affineBetaMeasure_isProbabilityMeasure
    (β θ x1 x2 : ℝ)
    (hβ : 1 ≤ β) (hθ : θ = β / 2)
    : IsProbabilityMeasure (affineBetaMeasure θ x1 x2) := by
  exact LaguerrePilot.Internal.affineBetaMeasure_isProbabilityMeasure β θ x1 x2 hβ hθ

end LaguerrePilot
