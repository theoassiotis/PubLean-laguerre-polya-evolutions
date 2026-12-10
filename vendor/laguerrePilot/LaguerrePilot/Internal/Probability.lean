module

public import LaguerrePilot.Frozen.AffineBetaMeasure
public import LaguerrePilot.Internal.Parameters

public section

open MeasureTheory ProbabilityTheory

namespace LaguerrePilot.Internal

/-- The actual affine pushforward of the symmetric Beta probability measure. -/
theorem affineBetaMeasure_isProbabilityMeasure
    (β θ x1 x2 : ℝ)
    (hβ : 1 ≤ β) (hθ : θ = β / 2)
    : IsProbabilityMeasure (affineBetaMeasure θ x1 x2) := by
  have hpos := theta_pos β θ hβ hθ
  let := isProbabilityMeasureBeta hpos hpos
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

end LaguerrePilot.Internal
