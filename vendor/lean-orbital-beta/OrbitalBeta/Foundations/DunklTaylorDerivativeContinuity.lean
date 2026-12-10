module

public import OrbitalBeta.Foundations.DunklTaylorAnalytic

/-! The actual ordinary differential series converges uniformly on bounded
coordinate boxes and is continuous on the entire finite complex Pi space.
These facts supply continuity at collision hyperplanes without dividing by
coordinate differences. -/
@[expose] public section
noncomputable section
open MvPolynomial Filter Set
open scoped Topology BigOperators
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem continuous_complexPolynomialDifferential (p : MvPolynomial σ ℝ) :
    Continuous (complexPolynomialDifferential p) := by
  unfold complexPolynomialDifferential
  apply continuous_finsetSum
  intro i _
  exact (differentiable_complexPolynomial (pderiv i p)).continuous.smul continuous_const

theorem tendstoUniformlyOn_dunklTaylorDifferential (κ : ℝ) (hκ : 0 ≤ κ)
    (a : σ → ℝ) (R : ℝ) (hR : 1 ≤ R) :
    TendstoUniformlyOn
      (fun s : Finset ℕ => fun z => ∑ n ∈ s,
        complexPolynomialDifferential (dunklHomogeneousTaylor κ hκ a n) z)
      (dunklTaylorDifferential κ hκ a) atTop {z : σ → ℂ | ∀ i, ‖z i‖ ≤ R} :=
  tendstoUniformlyOn_tsum (summable_dunklTaylorDifferential_majorant a R)
    (fun n z hz => norm_complexPolynomialDifferential_dunklHomogeneousTaylor_le
      κ hκ a n R hR z hz)

theorem continuous_dunklTaylorDifferential (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ) :
    Continuous (dunklTaylorDifferential κ hκ a) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let R := max 1 (‖z‖+1)
  have hR : 1 ≤ R := le_max_left _ _
  have hc : ContinuousOn (dunklTaylorDifferential κ hκ a) (Metric.closedBall 0 R) := by
    apply continuousOn_tsum
      (fun n => (continuous_complexPolynomialDifferential
        (dunklHomogeneousTaylor κ hκ a n)).continuousOn)
      (summable_dunklTaylorDifferential_majorant a R)
    intro n w hw
    exact norm_complexPolynomialDifferential_dunklHomogeneousTaylor_le κ hκ a n R hR w
      (fun i => (norm_le_pi_norm w i).trans (by simpa using hw))
  apply hc.continuousAt
  apply Metric.closedBall_mem_nhds_of_mem
  change dist z 0 < R
  rw [dist_zero_right]
  exact (lt_add_one ‖z‖).trans_le (le_max_right _ _)

theorem continuous_fderiv_dunklTaylorSum (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ) :
    Continuous (fun z => fderiv ℂ (dunklTaylorSum κ hκ a) z) := by
  simpa only [fderiv_dunklTaylorSum] using continuous_dunklTaylorDifferential κ hκ a

end OrbitalBeta.Foundations
