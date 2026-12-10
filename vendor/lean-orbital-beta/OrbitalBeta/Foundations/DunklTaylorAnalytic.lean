module

public import OrbitalBeta.Foundations.DunklTaylorSum
public import OrbitalBeta.Foundations.DunklTaylorDifferentialBounds
public import Mathlib.Analysis.Calculus.SmoothSeries

/-! The actually constructed normally convergent Dunkl Taylor sum is
complex Frechet differentiable on the WHOLE finite-dimensional Pi space.
The proof supplies locally summable ordinary differentials. No orbital
representation, inversion or limiting product theorem is asserted. -/
@[expose] public section
noncomputable section
open MvPolynomial Filter Set
open scoped Topology BigOperators
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

def dunklTaylorDifferential (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ) (z : σ → ℂ) :
    (σ → ℂ) →L[ℂ] ℂ :=
  ∑' n, complexPolynomialDifferential (dunklHomogeneousTaylor κ hκ a n) z

theorem summable_dunklTaylorDifferential (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) (z : σ → ℂ) :
    Summable (fun n => complexPolynomialDifferential (dunklHomogeneousTaylor κ hκ a n) z) := by
  let R := max 1 ‖z‖
  exact Summable.of_norm_bounded (summable_dunklTaylorDifferential_majorant a R)
    (fun n => norm_complexPolynomialDifferential_dunklHomogeneousTaylor_le κ hκ a n R
      (le_max_left _ _) z (fun i => (norm_le_pi_norm z i).trans (le_max_right _ _)))

theorem hasFDerivAt_dunklTaylorSum (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) (z : σ → ℂ) :
    HasFDerivAt (dunklTaylorSum κ hκ a) (dunklTaylorDifferential κ hκ a z) z := by
  let R := max 1 (‖z‖+1)
  have hR : 1 ≤ R := le_max_left _ _
  have hz : z ∈ Metric.ball (0 : σ → ℂ) R := by
    change dist z 0 < R
    rw [dist_zero_right]
    exact (lt_add_one ‖z‖).trans_le (le_max_right _ _)
  exact hasFDerivAt_tsum_of_isPreconnected
    (summable_dunklTaylorDifferential_majorant a R) Metric.isOpen_ball
    (convex_ball (0 : σ → ℂ) R).isPreconnected
    (fun n w _ => hasFDerivAt_complexPolynomial (dunklHomogeneousTaylor κ hκ a n) w)
    (fun n w hw => norm_complexPolynomialDifferential_dunklHomogeneousTaylor_le
      κ hκ a n R hR w (fun i => (norm_le_pi_norm w i).trans
        (le_of_lt (by simpa using hw))))
    hz (summable_dunklHomogeneousTaylorEval κ hκ a z) hz

theorem differentiable_dunklTaylorSum (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ) :
    Differentiable ℂ (dunklTaylorSum κ hκ a) :=
  fun z => (hasFDerivAt_dunklTaylorSum κ hκ a z).differentiableAt

theorem fderiv_dunklTaylorSum (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ) (z : σ → ℂ) :
    fderiv ℂ (dunklTaylorSum κ hκ a) z = dunklTaylorDifferential κ hκ a z :=
  (hasFDerivAt_dunklTaylorSum κ hκ a z).fderiv

end OrbitalBeta.Foundations
