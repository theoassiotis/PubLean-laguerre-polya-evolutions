module

public import OrbitalBeta.Foundations.AnalyticSwapPowerSeries
public import OrbitalBeta.Foundations.AnalyticPolynomialDerivative
public import OrbitalBeta.Foundations.DunklComplexPolynomialEvaluation

/-! The exact degree shift of the actual integral divided-difference series.
This is a formal coefficient identity for arbitrary multilinear series;
convergence of a competitor is not an extra premise of this algebraic step. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MvPolynomial
open scoped Topology
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem analyticPolynomialCoefficients_analyticSwapPowerSeries
    (p : FormalMultilinearSeries ℂ (σ → ℂ) ℂ) (i j : σ) (n : ℕ) :
    analyticPolynomialCoefficients (analyticSwapPowerSeries p i j) n =
      swapDividedDifference i j (analyticPolynomialCoefficients p (n+1)) := by
  apply MvPolynomial.funext
  intro z
  have hq : ∀ k, Continuous (fun t => swapDerivativeSeries p i j t k) :=
    fun k => continuous_swapSegmentCoefficient k i j (p.derivSeries k)
  calc
    _ = ∫ t in (0:ℝ)..1, swapDerivativeSeries p i j t n (fun _ => z) :=
      (eval_analyticPolynomialCoefficients (analyticSwapPowerSeries p i j) n z).trans
        (integratedPowerSeries_apply (swapDerivativeSeries p i j) hq n (fun _ => z))
    _ = analyticSwapDividedDifference i j
        (fun w : σ → ℂ => eval w (analyticPolynomialCoefficients p (n+1))) z := by
      unfold analyticSwapDividedDifference
      apply intervalIntegral.integral_congr
      intro t _
      simp only [swapDerivativeSeries, swapSegmentCoefficientOperator_apply]
      rw [derivSeries_apply_const_eq_fderiv]
    _ = _ := analyticSwapDividedDifference_eval_complexPolynomial i j _ z

end OrbitalBeta.Foundations
