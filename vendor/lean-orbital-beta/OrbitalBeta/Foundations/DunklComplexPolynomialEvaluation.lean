module

public import OrbitalBeta.Foundations.DunklComplexification
public import OrbitalBeta.Foundations.DunklAnalyticLinearity
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! Agreement of the actual analytic operators with polynomial operators for
arbitrary complex coefficients, including every collision point. -/
@[expose] public section
noncomputable section
open MvPolynomial
open scoped Topology BigOperators
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

omit [Fintype σ] [DecidableEq σ] in
theorem eval_complexifyPolynomial (r : MvPolynomial σ ℝ) (z : σ → ℂ) :
    eval z (complexifyPolynomial r) = aeval z r := by
  simp only [complexifyPolynomial, eval_map, aeval_def]
  rfl

omit [DecidableEq σ] in
theorem differentiable_eval_complexPolynomial (p : MvPolynomial σ ℂ) :
    Differentiable ℂ (fun z : σ → ℂ => eval z p) := by
  have h : ContDiff ℂ 1 (fun z : σ → ℂ => eval z p) :=
    (AnalyticOnNhd.eval_mvPolynomial p).contDiff
  exact h.differentiable one_ne_zero

omit [DecidableEq σ] in
theorem continuous_fderiv_eval_complexPolynomial (p : MvPolynomial σ ℂ) :
    Continuous (fun z : σ → ℂ => fderiv ℂ (fun w => eval w p) z) := by
  have h : ContDiff ℂ 1 (fun z : σ → ℂ => eval z p) :=
    (AnalyticOnNhd.eval_mvPolynomial p).contDiff
  exact h.continuous_fderiv one_ne_zero

/-- The integral divided difference agrees with the actual polynomial quotient
for any complex-coefficient polynomial, including collisions and i=j. -/
theorem analyticSwapDividedDifference_eval_complexPolynomial (i j : σ)
    (p : MvPolynomial σ ℂ) (z : σ → ℂ) :
    analyticSwapDividedDifference i j (fun w => eval w p) z =
      eval z (swapDividedDifference i j p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    let r : MvPolynomial σ ℝ := monomial d 1
    have hm : monomial d c = C c * complexifyPolynomial r := by
      simp [r, complexifyPolynomial, C_mul_monomial]
    have hfun : (fun w : σ → ℂ => eval w (monomial d c)) =
        fun w => c * aeval w r := by
      funext w
      rw [hm, map_mul, eval_C, eval_complexifyPolynomial]
    rw [hfun, analyticSwapDividedDifference_const_mul i j _
      (differentiable_complexPolynomial r), analyticSwapDividedDifference_complexPolynomial,
      hm, swapDividedDifference_C_mul, ← complexifyPolynomial_swapDividedDifference]
    simp only [map_mul, eval_C, eval_complexifyPolynomial]
  | add p q hp hq =>
    have hfun : (fun w : σ → ℂ => eval w (p+q)) = fun w => eval w p+eval w q := by
      funext w
      exact map_add (eval w) p q
    rw [hfun, analyticSwapDividedDifference_add i j _ _
      (differentiable_eval_complexPolynomial p) (differentiable_eval_complexPolynomial q)
      (continuous_fderiv_eval_complexPolynomial p) (continuous_fderiv_eval_complexPolynomial q),
      hp, hq, swapDividedDifference_add, map_add]

/-- The global analytic Dunkl operator equals the actual complex-coefficient
polynomial operator at every complex point, including every collision. -/
theorem dunklAnalytic_eval_complexPolynomial (κ : ℝ) (i : σ)
    (p : MvPolynomial σ ℂ) (z : σ → ℂ) :
    dunklAnalytic κ i (fun w => eval w p) z =
      eval z (dunklPolynomial (κ : ℂ) i p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    let r : MvPolynomial σ ℝ := monomial d 1
    have hm : monomial d c = C c * complexifyPolynomial r := by
      simp [r, complexifyPolynomial, C_mul_monomial]
    have hfun : (fun w : σ → ℂ => eval w (monomial d c)) =
        fun w => c * aeval w r := by
      funext w
      rw [hm, map_mul, eval_C, eval_complexifyPolynomial]
    rw [hfun, dunklAnalytic_const_mul κ i _ (differentiable_complexPolynomial r),
      dunklAnalytic_complexPolynomial, hm, dunklPolynomial_C_mul,
      ← complexifyPolynomial_dunklPolynomial]
    simp only [map_mul, eval_C, eval_complexifyPolynomial]
  | add p q hp hq =>
    have hfun : (fun w : σ → ℂ => eval w (p+q)) = fun w => eval w p+eval w q := by
      funext w
      exact map_add (eval w) p q
    rw [hfun, dunklAnalytic_add κ i _ _
      (differentiable_eval_complexPolynomial p) (differentiable_eval_complexPolynomial q)
      (continuous_fderiv_eval_complexPolynomial p) (continuous_fderiv_eval_complexPolynomial q),
      hp, hq, map_add, map_add]

end OrbitalBeta.Foundations
