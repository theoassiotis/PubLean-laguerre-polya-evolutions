module

public import OrbitalBeta.Boundary.DixonAnderson
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Feller kernels act continuously on probability measures. In particular,
the actual Dixon–Anderson coherence identity is closed under weak limits. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BoundedContinuousFunction

namespace OrbitalBeta.Foundations

section Feller

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [TopologicalSpace X] [TopologicalSpace Y]
  [OpensMeasurableSpace Y]
  (κ : Kernel X Y) [IsMarkovKernel κ]
  (hκ : Continuous (fun x => (κ x).toProbabilityMeasure))

/-- Integrating a bounded continuous function against a Feller Markov kernel
gives a bounded continuous function, with the original uniform bound. -/
def fellerTestFunction (g : Y →ᵇ ℝ) : X →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => ∫ y, g y ∂κ x)
    (by simpa only [Measure.coe_toProbabilityMeasure] using
      (ProbabilityMeasure.continuous_iff_forall_continuous_integral.mp hκ g))
    ‖g‖ (fun x => by simpa using g.norm_integral_le_mul_norm (κ x))

@[simp]
theorem fellerTestFunction_apply (g : Y →ᵇ ℝ) (x : X) :
    fellerTestFunction κ hκ g x = ∫ y, g y ∂κ x := rfl

theorem norm_fellerTestFunction_le (g : Y →ᵇ ℝ) :
    ‖fellerTestFunction κ hκ g‖ ≤ ‖g‖ :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (norm_nonneg _) _

variable [OpensMeasurableSpace X]
include hκ

/-- Composition with a Feller Markov kernel preserves arbitrary-filter weak
convergence of probability measures. -/
theorem tendsto_comp_probabilityMeasure {I : Type*} {l : Filter I}
    {μs : I → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μs l (𝓝 μ)) :
    Tendsto (fun i => (κ ∘ₘ (μs i : Measure X)).toProbabilityMeasure) l
      (𝓝 (κ ∘ₘ (μ : Measure X)).toProbabilityMeasure) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  have hi (ν : ProbabilityMeasure X) :
      ∫ y, g y ∂(κ ∘ₘ (ν : Measure X)) =
        ∫ x, fellerTestFunction κ hκ g x ∂(ν : Measure X) := by
    rw [Measure.comp_eq_comp_const_apply]
    exact Kernel.integral_comp (g.integrable _)
  simpa only [Measure.coe_toProbabilityMeasure, hi] using
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ
      (fellerTestFunction κ hκ g))

/-- The action of a Feller Markov kernel is continuous for weak convergence. -/
theorem continuous_comp_probabilityMeasure :
    Continuous (fun μ : ProbabilityMeasure X =>
      (κ ∘ₘ (μ : Measure X)).toProbabilityMeasure) := by
  apply continuous_iff_continuousAt.mpr
  intro μ
  exact tendsto_comp_probabilityMeasure κ hκ tendsto_id

/-- If two convergent families satisfy a kernel identity eventually, their
limits satisfy the same identity. The Hausdorff hypothesis only serves to
identify the two weak limits on the target space. -/
theorem comp_eq_of_tendsto [T2Space (ProbabilityMeasure Y)]
    {I : Type*} {l : Filter I} [l.NeBot]
    {μs : I → ProbabilityMeasure X} {νs : I → ProbabilityMeasure Y}
    {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    (hμ : Tendsto μs l (𝓝 μ)) (hν : Tendsto νs l (𝓝 ν))
    (hlink : ∀ᶠ i in l, (νs i : Measure Y) = κ ∘ₘ (μs i : Measure X)) :
    (ν : Measure Y) = κ ∘ₘ (μ : Measure X) := by
  have heq : νs =ᶠ[l] (fun i => (κ ∘ₘ (μs i : Measure X)).toProbabilityMeasure) := by
    filter_upwards [hlink] with i hi
    exact ProbabilityMeasure.toMeasure_injective (by simpa using hi)
  have hlim := tendsto_comp_probabilityMeasure κ hκ hμ
  have h := tendsto_nhds_unique hν (hlim.congr' heq.symm)
  exact congrArg (fun p : ProbabilityMeasure Y => (p : Measure Y)) h

end Feller

open Draft

/-- Actual Dixon–Anderson coherence survives weak limits of both row laws,
for every positive finite theta and theta=infinity, including weak rows. -/
theorem dixonAnderson_comp_eq_of_tendsto (θ : Theta) (N : ℕ)
    {I : Type*} {l : Filter I} [l.NeBot]
    {μs : I → ProbabilityMeasure (Row (N+2))}
    {νs : I → ProbabilityMeasure (Row (N+1))}
    {μ : ProbabilityMeasure (Row (N+2))} {ν : ProbabilityMeasure (Row (N+1))}
    (hμ : Tendsto μs l (𝓝 μ)) (hν : Tendsto νs l (𝓝 ν))
    (hlink : ∀ᶠ i in l, (νs i : Measure (Row (N+1))) =
      dixonAnderson θ N ∘ₘ (μs i : Measure (Row (N+2)))) :
    (ν : Measure (Row (N+1))) = dixonAnderson θ N ∘ₘ (μ : Measure (Row (N+2))) :=
  comp_eq_of_tendsto (dixonAnderson θ N) (dixonAnderson_feller θ N) hμ hν hlink

end OrbitalBeta.Foundations
