module

public import LaguerrePilot.Imports
import Mathlib.Tactic.Linarith

public section

namespace LaguerrePilot.Internal

 
lemma theta_pos (β θ : ℝ) (hβ : 1 ≤ β) (hθ : θ = β / 2) : 0 < θ := by
  linarith only [hβ, hθ]

end LaguerrePilot.Internal
