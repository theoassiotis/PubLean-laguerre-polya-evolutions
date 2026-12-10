module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-! Pointwise weak limits of measurable probability-law families are
measurable in the existing Giry structure. No Borel or standard-Borel
structure on the space of probability measures is assumed. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set TopologicalSpace
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace OrbitalBeta.Foundations

/-- Nonnegative bounded-continuous integrals of the pointwise weak limit
are measurable, by taking pointwise limits of the corresponding integrals. -/
theorem measurable_lintegral_probabilityMeasure_of_tendsto
    {S Y : Type*} [MeasurableSpace S] [TopologicalSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μs : ℕ → S → ProbabilityMeasure Y) (μ : S → ProbabilityMeasure Y)
    (hμs : ∀ n, Measurable (μs n))
    (hlim : ∀ x, Tendsto (fun n => μs n x) atTop (𝓝 (μ x)))
    (f : Y →ᵇ ℝ≥0) :
    Measurable (fun x => ∫⁻ y, f y ∂(μ x : Measure Y)) := by
  apply measurable_of_tendsto_metrizable
    (f := fun n x => ∫⁻ y, f y ∂(μs n x : Measure Y))
  · intro n
    exact (Measure.measurable_lintegral
      (ENNReal.continuous_coe.comp f.continuous).measurable).comp
      (measurable_subtype_coe.comp (hμs n))
  · exact tendsto_pi_nhds.mpr fun x =>
      (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp (hlim x)) f

/-- Measurable probability families remain Giry-measurable under
pointwise weak sequential limits over a pseudo-metrizable Borel space.
In particular, the theorem applies to Polish output spaces without any
measurable/topological compatibility assumption on their law spaces. -/
theorem measurable_probabilityMeasure_of_tendsto
    {S Y : Type*} [MeasurableSpace S] [TopologicalSpace Y]
    [PseudoMetrizableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μs : ℕ → S → ProbabilityMeasure Y) (μ : S → ProbabilityMeasure Y)
    (hμs : ∀ n, Measurable (μs n))
    (hlim : ∀ x, Tendsto (fun n => μs n x) atTop (𝓝 (μ x))) :
    Measurable μ := by
  let : PseudoMetricSpace Y := TopologicalSpace.pseudoMetrizableSpacePseudoMetric Y
  have : ∀ x, IsProbabilityMeasure (μ x : Measure Y) := fun _ => inferInstance
  apply Measurable.subtype_mk
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (μ := fun x => (μ x : Measure Y))
    (S := {E : Set Y | IsClosed E})
    (by rw [BorelSpace.measurable_eq (α := Y), borel_eq_generateFrom_isClosed])
    isPiSystem_isClosed
  intro E hE
  apply measurable_of_tendsto_metrizable
    (f := fun n x => ∫⁻ y,
      thickenedIndicator (show 0 < (1 : ℝ) / (n+1) by positivity) E y
      ∂(μ x : Measure Y))
  · intro n
    exact measurable_lintegral_probabilityMeasure_of_tendsto μs μ hμs hlim _
  · apply tendsto_pi_nhds.mpr
    intro x
    exact tendsto_lintegral_thickenedIndicator_of_isClosed
      (μ x : Measure Y) hE (fun n => by positivity)
      tendsto_one_div_add_atTop_nhds_zero_nat

end OrbitalBeta.Foundations
