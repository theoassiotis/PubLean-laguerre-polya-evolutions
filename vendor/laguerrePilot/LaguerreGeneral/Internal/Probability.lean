module

public import LaguerreGeneral.Internal.SimplexIntegral

public section

open MeasureTheory

namespace LaguerreGeneral.Internal

/-- The literal source measure is normalized in every dimension for positive
shape, including signed strict upper-node tuples. -/
lemma dixonAnderson_probability_of_pos (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : Fin (n + 1) → ℝ) (hxs : StrictMono x) :
    IsProbabilityMeasure (dixonAndersonMeasureExpr n θ x) := by
  constructor
  rw [dixonAnderson_mass_eq_simplex_integral n θ x hxs,
    lintegral_simplexDensityExpr_eq_one n θ hθ]

set_option linter.unusedVariables false in
 
theorem dixonAnderson_probability
    (n : ℕ) (hn : 0 < n) (β θ : ℝ)
    (hβ : 1 ≤ β) (hθ : θ = β / 2)
    (x : Fin (n + 1) → ℝ)
    (hx0 : ∀ i, 0 ≤ x i) (hxs : StrictMono x)
    : IsProbabilityMeasure (dixonAndersonMeasureExpr n θ x) := by
  have hθpos : 0 < θ := by linarith only [hβ, hθ]
  exact dixonAnderson_probability_of_pos n θ hθpos x hxs

end LaguerreGeneral.Internal
