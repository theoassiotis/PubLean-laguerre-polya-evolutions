module

public import OrbitalBeta.Foundations.SwapSegmentMultilinear
public import OrbitalBeta.Foundations.IntegratedPowerSeries
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! Genuine analytic germ data for the ACTUAL integral swap divided difference,
for arbitrary convergent multilinear series. No special kernel estimate or
holomorphy-to-analyticity assertion is used. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped Topology ENNReal
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

def swapDerivativeSeries (p : FormalMultilinearSeries ℂ (σ → ℂ) ℂ)
    (i j : σ) (t : ℝ) : FormalMultilinearSeries ℂ (σ → ℂ) ℂ := fun n =>
  swapSegmentCoefficientOperator n i j t (p.derivSeries n)

def analyticSwapPowerSeries (p : FormalMultilinearSeries ℂ (σ → ℂ) ℂ)
    (i j : σ) : FormalMultilinearSeries ℂ (σ → ℂ) ℂ :=
  integratedPowerSeries (swapDerivativeSeries p i j)

theorem norm_swapDerivativeSeries_le (p : FormalMultilinearSeries ℂ (σ → ℂ) ℂ)
    (i j : σ) (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖swapDerivativeSeries p i j t n‖ ≤ ‖p.derivSeries n‖ :=
  norm_swapSegmentCoefficientOperator_apply_le n i j t ht _

theorem hasFPowerSeriesOnBall_swapDerivativeIntegrand
    {f : (σ → ℂ) → ℂ} {p : FormalMultilinearSeries ℂ (σ → ℂ) ℂ} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f p 0 r) (i j : σ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    HasFPowerSeriesOnBall (fun z => fderiv ℂ f (swapSegment i j z t)
      (Pi.single i 1-Pi.single j 1)) (swapDerivativeSeries p i j t) 0 r := by
  refine ⟨hf.fderiv.r_le.trans (FormalMultilinearSeries.radius_le_of_le
    (fun n => norm_swapDerivativeSeries_le p i j n t ht)), hf.r_pos, ?_⟩
  intro z hz
  have hnorm : ‖swapSegment i j z t‖ ≤ ‖z‖ := by
    rw [← swapSegmentLinear_apply]
    exact ((swapSegmentLinear i j t).le_opNorm z).trans
      (mul_le_of_le_one_left (norm_nonneg z) (norm_swapSegmentLinear_le i j t ht))
  have hmem : swapSegment i j z t ∈ Metric.eball (0 : σ → ℂ) r := by
    simp only [Metric.mem_eball, edist_eq_enorm_sub, sub_zero] at hz ⊢
    have hle : ‖swapSegment i j z t‖ₑ ≤ ‖z‖ₑ := by
      simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hnorm
    exact hle.trans_lt hz
  have hs := (ContinuousLinearMap.apply ℂ ℂ
    (Pi.single i 1-Pi.single j 1 : σ → ℂ)).hasSum (hf.fderiv.hasSum hmem)
  simpa only [swapDerivativeSeries, swapSegmentCoefficientOperator_apply, zero_add, ContinuousLinearMap.apply_apply] using hs

theorem hasFPowerSeriesOnBall_analyticSwapDividedDifference
    {f : (σ → ℂ) → ℂ} {p : FormalMultilinearSeries ℂ (σ → ℂ) ℂ} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f p 0 r) (i j : σ) :
    HasFPowerSeriesOnBall (analyticSwapDividedDifference i j f)
      (analyticSwapPowerSeries p i j) 0 r := by
  apply hasFPowerSeriesOnBall_integral (swapDerivativeSeries p i j) p.derivSeries
    (fun t z => fderiv ℂ f (swapSegment i j z t) (Pi.single i 1-Pi.single j 1))
    r hf.r_pos hf.fderiv.r_le
  · intro n
    exact continuous_swapSegmentCoefficient n i j (p.derivSeries n)
  · intro n t ht
    exact norm_swapDerivativeSeries_le p i j n t ht
  · intro t ht
    exact hasFPowerSeriesOnBall_swapDerivativeIntegrand hf i j t ht

theorem hasFPowerSeriesAt_analyticSwapDividedDifference
    {f : (σ → ℂ) → ℂ} {p : FormalMultilinearSeries ℂ (σ → ℂ) ℂ}
    (hf : HasFPowerSeriesAt f p 0) (i j : σ) :
    HasFPowerSeriesAt (analyticSwapDividedDifference i j f) (analyticSwapPowerSeries p i j) 0 := by
  obtain ⟨r,hr⟩ := hf
  exact ⟨r,hasFPowerSeriesOnBall_analyticSwapDividedDifference hr i j⟩

theorem analyticAt_analyticSwapDividedDifference
    {f : (σ → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0) (i j : σ) :
    AnalyticAt ℂ (analyticSwapDividedDifference i j f) 0 := by
  obtain ⟨p,hp⟩ := hf
  exact ⟨analyticSwapPowerSeries p i j,hasFPowerSeriesAt_analyticSwapDividedDifference hp i j⟩

end OrbitalBeta.Foundations
