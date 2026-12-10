module

public import LaguerrePilot.Frozen.Affine
public import LaguerrePilot.Frozen.LinkExpr
public import LaguerrePilot.Internal.Parameters
public import LaguerrePilot.Internal.BetaFacts
import Mathlib.Tactic.Ring

public section

open MeasureTheory ProbabilityTheory

namespace LaguerrePilot.Internal

/-- The integral definition of the link evaluates to the midpoint on affine functions. -/
theorem linkExpr_affine
    (β θ c0 c1 x1 x2 : ℝ)
    (hβ : 1 ≤ β) (hθ : θ = β / 2)
    : linkExpr θ (affine c0 c1) x1 x2 =
      c0 + c1 * ((x1 + x2) / 2) := by
  have hpos := theta_pos β θ hβ hθ
  let := isProbabilityMeasureBeta hpos hpos
  have hu := beta_integrable_id θ hpos
  have hf : Continuous (affine c0 c1) := by unfold affine; fun_prop
  unfold linkExpr affineBetaMeasure
  rw [integral_map (by fun_prop) hf.aestronglyMeasurable]
  change (∫ u, c0 + c1 * (x1 + (x2 - x1) * u) ∂betaMeasure θ θ) = _
  have hpart : Integrable (fun u : ℝ => (x2 - x1) * u) (betaMeasure θ θ) :=
    hu.const_mul (x2 - x1)
  have hlin : Integrable (fun u : ℝ => c1 * (x1 + (x2 - x1) * u))
      (betaMeasure θ θ) := ((integrable_const x1).add hpart).const_mul c1
  rw [integral_add (integrable_const c0) hlin, integral_const_mul,
    integral_add (integrable_const x1) hpart,
    integral_const_mul, beta_mean θ hpos, integral_const, integral_const]
  simp only [probReal_univ, one_smul]
  ring

end LaguerrePilot.Internal
