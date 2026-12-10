module

public import LaguerreEvolution.Internal.GaussianProjectiveExtensionContent
public import Mathlib.Probability.BrownianMotion.GaussianProjectiveFamily

/-! The real Gaussian cylinder family is extended to an actual probability measure.
All finite-dimensional Brownian laws are obtained from this constructed measure. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace LaguerreGeneral.Internal.GaussianProjectiveExtension

/-- The probability measure on real processes whose cylinder laws are Brownian Gaussian laws. -/
noncomputable def brownianProjectiveLimit : Measure (ℝ≥0 → ℝ) :=
  realProjectiveLimit BrownianReal.isProjectiveMeasureFamily_projectiveFamily

theorem isProjectiveLimit_brownianProjectiveLimit :
    IsProjectiveLimit brownianProjectiveLimit BrownianReal.projectiveFamily :=
  isProjectiveLimit_realProjectiveLimit BrownianReal.isProjectiveMeasureFamily_projectiveFamily

instance isProbabilityMeasure_brownianProjectiveLimit :
    IsProbabilityMeasure brownianProjectiveLimit :=
  isProjectiveLimit_brownianProjectiveLimit.isProbabilityMeasure

/-- An unconditional existence theorem for the Brownian Gaussian projective family. -/
theorem exists_brownianProjectiveLimit :
    ∃ μ : Measure (ℝ≥0 → ℝ), IsProbabilityMeasure μ ∧
      IsProjectiveLimit μ BrownianReal.projectiveFamily :=
  ⟨brownianProjectiveLimit, inferInstance, isProjectiveLimit_brownianProjectiveLimit⟩

end LaguerreGeneral.Internal.GaussianProjectiveExtension
