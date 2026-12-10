module

public import OrbitalBeta.Draft.Consumer
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace OrbitalBeta.Audit

example (t : Draft.PositiveTheta) : IsProbabilityMeasure (gammaMeasure t.val 1) :=
  isProbabilityMeasure_gammaMeasure t.property zero_lt_one

example (μ : ℝ) (v : ℝ≥0) (x : ℝ) :
    charFun (gaussianReal μ v) x =
      Complex.exp (x * μ * Complex.I - v * x^2 / 2) :=
  charFun_gaussianReal x

/-- Exact Mathlib consumer for the measurable-extractor interface. -/
example {X : Type*} [MeasurableSpace X] (f : ℕ → X → ℝ)
    (hf : ∀ n, Measurable (f n)) :
    MeasurableSet {x | ∃ c, Filter.Tendsto (fun n => f n x) Filter.atTop (nhds c)} :=
  measurableSet_exists_tendsto hf

#print axioms measurableSet_exists_tendsto

#check Draft.Theorem113
#check Draft.Theorem116
#check Draft.Theorem36
#check Draft.MainResults
#check Draft.BoundaryInterface
#check Draft.MeasurableOVExtractor
#print axioms isProbabilityMeasure_gammaMeasure
#print axioms charFun_gaussianReal
#print axioms Draft.IsDixonAnderson
#print axioms Draft.Coherent
#print axioms Draft.Extremal
#print axioms Draft.characteristic
#print axioms Draft.Theorem113
#print axioms Draft.Theorem116
#print axioms Draft.MainResults

end OrbitalBeta.Audit
