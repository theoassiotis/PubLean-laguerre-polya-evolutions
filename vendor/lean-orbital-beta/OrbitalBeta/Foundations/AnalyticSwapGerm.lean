module

public import OrbitalBeta.Foundations.SwapSegmentLinear
public import OrbitalBeta.Foundations.DunklTaylorGlobalEigenfunction
public import Mathlib.Analysis.Calculus.FDeriv.Congr

/-! Locality at zero of the actual integral divided difference and Dunkl
operator. The swap contractions keep the entire integration segment inside
one common neighborhood; no differentiability hypothesis is required for
congruence of the total Fréchet derivatives. -/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem analyticSwapDividedDifference_congr_germ (i j : σ)
    {f g : (σ → ℂ) → ℂ} (hfg : f =ᶠ[𝓝 (0 : σ → ℂ)] g) :
    analyticSwapDividedDifference i j f =ᶠ[𝓝 (0 : σ → ℂ)]
      analyticSwapDividedDifference i j g := by
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff_ball.mp hfg
  filter_upwards [Metric.ball_mem_nhds (0 : σ → ℂ) hr] with z hz
  unfold analyticSwapDividedDifference
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (0:ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
  have hnorm : ‖swapSegment i j z t‖ ≤ ‖z‖ := by
    rw [← swapSegmentLinear_apply]
    exact ((swapSegmentLinear i j t).le_opNorm z).trans
      (mul_le_of_le_one_left (norm_nonneg z) (norm_swapSegmentLinear_le i j t ht'))
  have hmem : swapSegment i j z t ∈ Metric.ball (0 : σ → ℂ) r := by
    simpa only [Metric.mem_ball, dist_zero_right] using
      hnorm.trans_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hz)
  have heq : f =ᶠ[𝓝 (swapSegment i j z t)] g := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with w hw
    exact hball w hw
  exact congrArg (fun L : (σ → ℂ) →L[ℂ] ℂ => L (Pi.single i 1-Pi.single j 1))
    (heq.fderiv_eq (𝕜 := ℂ))

theorem dunklAnalytic_congr_germ (κ : ℝ) (i : σ)
    {f g : (σ → ℂ) → ℂ} (hfg : f =ᶠ[𝓝 (0 : σ → ℂ)] g) :
    dunklAnalytic κ i f =ᶠ[𝓝 (0 : σ → ℂ)] dunklAnalytic κ i g := by
  have hdd : ∀ᶠ z in 𝓝 (0 : σ → ℂ), ∀ j : σ,
      analyticSwapDividedDifference i j f z = analyticSwapDividedDifference i j g z :=
    eventually_all.mpr (fun j => analyticSwapDividedDifference_congr_germ i j hfg)
  filter_upwards [hfg.fderiv (𝕜 := ℂ), hdd] with z hz hdz
  simp only [dunklAnalytic, hz, hdz]

end OrbitalBeta.Foundations
