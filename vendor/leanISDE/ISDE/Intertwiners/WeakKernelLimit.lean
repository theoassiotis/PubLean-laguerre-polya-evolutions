import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Kernel.Basic

/-! A pointwise weak limit of probability kernels is a probability kernel.
The proof concerns the Giry measurable structure on measures. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace ISDE

variable {X E : Type*} [MeasurableSpace X] [TopologicalSpace E] [MeasurableSpace E]
  [BorelSpace E] [HasOuterApproxClosed E]

/-- Pointwise weak limits of Markov kernels are measurable as measure-valued maps. -/
theorem measurable_toMeasure_of_tendsto_markovKernel
    (Q : ℕ → Kernel X E) (hQ : ∀ n, IsMarkovKernel (Q n)) (μ : X → ProbabilityMeasure E)
    (h : ∀ x, Tendsto (fun n =>
      letI := hQ n
      (Q n x).toProbabilityMeasure) atTop (𝓝 (μ x))) :
    Measurable (fun x => (μ x).toMeasure) := by
  have hLin (f : E →ᵇ ℝ≥0) : Measurable (fun x => ∫⁻ y, f y ∂(μ x).toMeasure) := by
    have hf : Measurable (fun y => (f y : ℝ≥0∞)) := ENNReal.continuous_coe.measurable.comp f.continuous.measurable
    refine ENNReal.measurable_of_tendsto (fun n => (Measure.measurable_lintegral hf).comp (Q n).measurable)
      (tendsto_pi_nhds.mpr fun x => ?_)
    simpa only [Function.comp_apply, Measure.coe_toProbabilityMeasure] using
      ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp (h x) f
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    ((BorelSpace.measurable_eq (α := E)).trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed ?_
  intro S hS
  exact ENNReal.measurable_of_tendsto (fun n => hLin ((show IsClosed S from hS).apprSeq n))
    (tendsto_pi_nhds.mpr fun x => HasOuterApproxClosed.tendsto_lintegral_apprSeq hS (μ x).toMeasure)

/-- The Markov kernel with the specified pointwise weak limit laws. -/
noncomputable def weakKernelLimit
    (Q : ℕ → Kernel X E) (hQ : ∀ n, IsMarkovKernel (Q n)) (μ : X → ProbabilityMeasure E)
    (h : ∀ x, Tendsto (fun n =>
      letI := hQ n
      (Q n x).toProbabilityMeasure) atTop (𝓝 (μ x))) : Kernel X E :=
  ⟨fun x => (μ x).toMeasure, measurable_toMeasure_of_tendsto_markovKernel Q hQ μ h⟩

@[simp]
theorem weakKernelLimit_apply
    (Q : ℕ → Kernel X E) (hQ : ∀ n, IsMarkovKernel (Q n)) (μ : X → ProbabilityMeasure E)
    (h : ∀ x, Tendsto (fun n =>
      letI := hQ n
      (Q n x).toProbabilityMeasure) atTop (𝓝 (μ x))) (x : X) :
    weakKernelLimit Q hQ μ h x = (μ x).toMeasure := rfl

instance isMarkovKernel_weakKernelLimit
    (Q : ℕ → Kernel X E) (hQ : ∀ n, IsMarkovKernel (Q n)) (μ : X → ProbabilityMeasure E)
    (h : ∀ x, Tendsto (fun n =>
      letI := hQ n
      (Q n x).toProbabilityMeasure) atTop (𝓝 (μ x))) :
    IsMarkovKernel (weakKernelLimit Q hQ μ h) where
  isProbabilityMeasure x := (μ x).property

end ISDE
