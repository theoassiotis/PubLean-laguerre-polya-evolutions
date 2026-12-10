module

public import OrbitalBeta.Foundations.DunklTaylorBounds
public import OrbitalBeta.Foundations.PolynomialEvaluationBounds
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecificLimits.Normed

/-! Normal convergence of the ACTUAL constructed Dunkl Taylor series.
The sum is a candidate kernel; no orbital representation, inversion or
Bessel asymptotic theorem is asserted here. -/
@[expose] public section
noncomputable section
open MvPolynomial Filter Set
open scoped Topology BigOperators
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

def dunklHomogeneousTaylorEval (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ)
    (n : ℕ) (z : σ → ℂ) : ℂ :=
  MvPolynomial.eval₂ (algebraMap ℝ ℂ) z (dunklHomogeneousTaylor κ hκ a n)

def dunklTaylorSum (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ) (z : σ → ℂ) : ℂ :=
  ∑' n, dunklHomogeneousTaylorEval κ hκ a n z

theorem norm_dunklHomogeneousTaylorEval_le (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) (n : ℕ) (R : ℝ) (hR : 0 ≤ R)
    (z : σ → ℂ) (hz : ∀ i, ‖z i‖ ≤ R) :
    ‖dunklHomogeneousTaylorEval κ hκ a n z‖ ≤
      (((2 : ℝ)^Fintype.card σ)*spectralSize a*R)^n/(n.factorial : ℝ) := by
  have h := norm_eval₂_complex_homogeneous_le_geometric
    (dunklHomogeneousTaylor κ hκ a n) (dunklHomogeneousTaylor_isHomogeneous κ hκ a n)
    (spectralSize a^n/(n.factorial : ℝ)) R
    (div_nonneg (pow_nonneg (spectralSize_nonneg a) _) (by positivity)) hR
    (abs_coeff_dunklHomogeneousTaylor_le κ hκ a n) z hz
  apply h.trans_eq
  rw [mul_pow, mul_pow]
  ring

theorem summable_dunklHomogeneousTaylorEval (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) (z : σ → ℂ) :
    Summable (fun n => dunklHomogeneousTaylorEval κ hκ a n z) := by
  apply Summable.of_norm_bounded
    (Real.summable_pow_div_factorial (((2 : ℝ)^Fintype.card σ)*spectralSize a*‖z‖))
  intro n
  exact norm_dunklHomogeneousTaylorEval_le κ hκ a n ‖z‖ (norm_nonneg _) z
    (fun i => norm_le_pi_norm z i)

theorem tendstoUniformlyOn_dunklTaylorSum (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) (R : ℝ) (hR : 0 ≤ R) :
    TendstoUniformlyOn
      (fun s : Finset ℕ => fun z => ∑ n ∈ s, dunklHomogeneousTaylorEval κ hκ a n z)
      (dunklTaylorSum κ hκ a) atTop {z : σ → ℂ | ∀ i, ‖z i‖ ≤ R} :=
  tendstoUniformlyOn_tsum
    (Real.summable_pow_div_factorial (((2 : ℝ)^Fintype.card σ)*spectralSize a*R))
    (fun n z hz => norm_dunklHomogeneousTaylorEval_le κ hκ a n R hR z hz)

theorem continuous_dunklTaylorSum (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ) :
    Continuous (dunklTaylorSum κ hκ a) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let R := ‖z‖+1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hc : ContinuousOn (dunklTaylorSum κ hκ a) (Metric.closedBall 0 R) := by
    apply continuousOn_tsum
      (fun n => (differentiable_eval₂_complex (dunklHomogeneousTaylor κ hκ a n)).continuous.continuousOn)
      (Real.summable_pow_div_factorial (((2 : ℝ)^Fintype.card σ)*spectralSize a*R))
    intro n w hw
    exact norm_dunklHomogeneousTaylorEval_le κ hκ a n R hR w
      (fun i => (norm_le_pi_norm w i).trans (by simpa using hw))
  apply hc.continuousAt
  apply Metric.closedBall_mem_nhds_of_mem
  change dist z 0 < ‖z‖+1
  simpa only [dist_zero_right] using (lt_add_one ‖z‖)

end OrbitalBeta.Foundations
