module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! Actual finite measures are determined by compactly supported C² tests.
Both measures are dominated by their sum; the checked distribution theorem
identifies their actual Radon–Nikodym densities, then the checked RN theorem
recovers equality of measures. No Lebesgue-density assumption is needed. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal ContDiff

namespace MatrixBougerol.SmoothMeasureExt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Compact C² test integrals determine arbitrary finite Borel measures on
a finite-dimensional real normed space, including singular measures. -/
theorem finiteMeasure_ext_of_integral_contDiff_eq
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : E → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      (∫ x, f x ∂μ) = ∫ x, f x ∂ν) : μ = ν := by
  let ξ := μ+ν
  have hμ : μ ≪ ξ := (Measure.AbsolutelyContinuous.refl μ).add_right ν
  have hν : ν ≪ ξ := (Measure.AbsolutelyContinuous.refl ν).add_right' μ
  have hiμ : LocallyIntegrable (fun x => (μ.rnDeriv ξ x).toReal) ξ :=
    (Measure.integrable_toReal_rnDeriv (μ := μ) (ν := ξ)).locallyIntegrable
  have hiν : LocallyIntegrable (fun x => (ν.rnDeriv ξ x).toReal) ξ :=
    (Measure.integrable_toReal_rnDeriv (μ := ν) (ν := ξ)).locallyIntegrable
  have he : (fun x => (μ.rnDeriv ξ x).toReal) =ᵐ[ξ]
      fun x => (ν.rnDeriv ξ x).toReal := by
    apply ae_eq_of_integral_contDiff_smul_eq hiμ hiν
    intro f hf hc
    simpa only [smul_eq_mul,mul_comm] using
      (integral_toReal_rnDeriv_mul (f := f) hμ).trans
        ((h f (hf.of_le (by simp)) hc).trans (integral_toReal_rnDeriv_mul (f := f) hν).symm)
  have hr : μ.rnDeriv ξ =ᵐ[ξ] ν.rnDeriv ξ := by
    filter_upwards [he,Measure.rnDeriv_lt_top μ ξ,Measure.rnDeriv_lt_top ν ξ] with x hx hμx hνx
    have hh := congrArg ENNReal.ofReal hx
    simpa only [ENNReal.ofReal_toReal hμx.ne,ENNReal.ofReal_toReal hνx.ne] using hh
  calc
    μ = ξ.withDensity (μ.rnDeriv ξ) := (Measure.withDensity_rnDeriv_eq μ ξ hμ).symm
    _ = ξ.withDensity (ν.rnDeriv ξ) := withDensity_congr_ae hr
    _ = ν := Measure.withDensity_rnDeriv_eq ν ξ hν

/-- Probability-measure specialization with no moments or assumed density.
This is measure extensionality, not an invariant-measure assumption. -/
theorem probabilityMeasure_ext_of_integral_contDiff_eq
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ f : E → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      (∫ x, f x ∂μ) = ∫ x, f x ∂ν) : μ = ν :=
  finiteMeasure_ext_of_integral_contDiff_eq μ ν h

end MatrixBougerol.SmoothMeasureExt
