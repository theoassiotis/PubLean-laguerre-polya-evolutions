module

public import InterlacingDiffusions.Analysis.GaussianDerivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Actual derivatives of the Gaussian cumulative integral in its endpoint and
starting point, for the Brownian reflection boundary identities. -/

@[expose] public section

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal

namespace InterlacingDiffusions

/-- Differentiation in the endpoint of the actual cumulative integral. -/
theorem hasDerivAt_gaussianCDF_right {v : ℝ≥0} (hv : v ≠ 0) (x z : ℝ) :
    HasDerivAt (gaussianCDF v x) (gaussianPDFReal x v z) z := by
  have hi := integrable_gaussianPDFReal x v
  have hc : Continuous (gaussianPDFReal x v) :=
    continuous_iff_continuousAt.mpr fun u =>
      (hasDerivAt_gaussianPDFReal hv x u).continuousAt
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hi.intervalIntegrable (a := z) (b := z)) hc.aestronglyMeasurable.stronglyMeasurableAtFilter
    hc.continuousAt
  have h := (hasDerivAt_const z (gaussianCDF v x z)).add hd
  simp only [zero_add] at h
  apply h.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro r
  have he := intervalIntegral.integral_Iic_sub_Iic
    (a := z) (b := r) hi.integrableOn hi.integrableOn
  dsimp [gaussianCDF] at *
  linarith

theorem deriv_gaussianCDF_right {v : ℝ≥0} (hv : v ≠ 0) (x z : ℝ) :
    deriv (gaussianCDF v x) z = gaussianPDFReal x v z :=
  (hasDerivAt_gaussianCDF_right hv x z).deriv

/-- Differentiation in the Gaussian starting point.  The actual improper-tail
identity turns this into the negative endpoint derivative. -/
theorem hasDerivAt_gaussianCDF_mean {v : ℝ≥0} (hv : v ≠ 0) (x z : ℝ) :
    HasDerivAt (fun r : ℝ => gaussianCDF v r z) (-gaussianPDFReal x v z) x := by
  have h := (hasDerivAt_gaussianCDF_right hv z x).const_sub 1
  rw [gaussianPDFReal_comm v z x] at h
  apply h.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro r
  change gaussianCDF v r z = 1 - gaussianCDF v z r
  rw [← integral_gaussianPDFReal_Ici v r z,
    integral_gaussianPDFReal_right_tail hv z r]

theorem deriv_gaussianCDF_mean {v : ℝ≥0} (hv : v ≠ 0) (x z : ℝ) :
    deriv (fun r : ℝ => gaussianCDF v r z) x = -gaussianPDFReal x v z :=
  (hasDerivAt_gaussianCDF_mean hv x z).deriv

end InterlacingDiffusions
