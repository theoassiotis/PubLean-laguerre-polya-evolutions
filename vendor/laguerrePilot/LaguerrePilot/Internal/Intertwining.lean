module

public import LaguerrePilot.Frozen.Affine
public import LaguerrePilot.Frozen.LinkExpr
public import LaguerrePilot.Frozen.Laguerre1Expr
public import LaguerrePilot.Frozen.Laguerre2Expr
public import LaguerrePilot.Frozen.LinkAffine
public import LaguerrePilot.Frozen.Probability
import Mathlib.Tactic

public section

open MeasureTheory

namespace LaguerrePilot.Internal

 
lemma deriv_affine (c0 c1 : ℝ) : deriv (affine c0 c1) = fun _ => c1 := by
  funext y
  change deriv (fun z : ℝ => c0 + c1 * z) y = c1
  apply HasDerivAt.deriv
  simpa only [mul_one] using
    ((hasDerivAt_id' y).const_mul c1).const_add c0

/-- The one-particle differential expression is constant on affine test functions. -/
lemma laguerre1_affine (d θ c0 c1 : ℝ) :
    laguerre1Expr d θ (affine c0 c1) = fun _ => c1 * θ * d := by
  funext y
  simp only [laguerre1Expr, deriv_affine, deriv_const, mul_zero, zero_add]
  ring

set_option linter.unusedVariables false in
 
theorem laguerre_intertwining_affine
    (β θ d c0 c1 x1 x2 : ℝ)
    (hβ : 1 ≤ β) (hθ : θ = β / 2) (hd : 2 ≤ d)
    (hx1 : 0 ≤ x1) (hx12 : x1 < x2)
    : (laguerre2Expr (d - 2) θ (linkExpr θ (affine c0 c1)) x1 x2 =
        linkExpr θ (laguerre1Expr d θ (affine c0 c1)) x1 x2) ∧
      (laguerre2Expr (d - 2) θ (linkExpr θ (affine c0 c1)) x1 x2 =
        c1 * θ * d) ∧
      (linkExpr θ (laguerre1Expr d θ (affine c0 c1)) x1 x2 =
        c1 * θ * d) := by
  have hlink : linkExpr θ (affine c0 c1) = fun a b => c0 + c1 * ((a + b) / 2) := by
    funext a b
    exact LaguerrePilot.linkExpr_affine β θ c0 c1 a b hβ hθ
  have hp1 (b : ℝ) : (fun a => c0 + c1 * ((a + b) / 2)) =
      affine (c0 + c1 * b / 2) (c1 / 2) := by
    funext a
    unfold affine
    ring
  have hp2 (a : ℝ) : (fun b => c0 + c1 * ((a + b) / 2)) =
      affine (c0 + c1 * a / 2) (c1 / 2) := by
    funext b
    unfold affine
    ring
  have hleft : laguerre2Expr (d - 2) θ (linkExpr θ (affine c0 c1)) x1 x2 =
      c1 * θ * d := by
    rw [hlink]
    simp only [laguerre2Expr, hp1, hp2, deriv_affine, deriv_const, mul_zero, zero_add]
    field_simp [sub_ne_zero.mpr hx12.ne, sub_ne_zero.mpr hx12.ne']
    ring
  have hright : linkExpr θ (laguerre1Expr d θ (affine c0 c1)) x1 x2 =
      c1 * θ * d := by
    rw [laguerre1_affine]
    let := LaguerrePilot.affineBetaMeasure_isProbabilityMeasure β θ x1 x2 hβ hθ
    simp only [linkExpr, integral_const, probReal_univ, one_smul]
  exact ⟨hleft.trans hright.symm, hleft, hright⟩

end LaguerrePilot.Internal
