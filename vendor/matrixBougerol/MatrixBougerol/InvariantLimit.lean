module

public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Identifying an invariant probability from a common deterministic-start limit

This measure-theoretic lemma gives the invariant-law step in Theorem 1.1
conditional on its stated hypotheses. The lemma does not construct a transition
kernel or stationary law for equation (6).
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology BoundedContinuousFunction

namespace MatrixBougerol

/-- If the same probability is the weak limit from every deterministic start,
any invariant probability equals it. A semigroup or Feller hypothesis is not
needed for this implication: measurability, boundedness and invariance suffice.
The sequence can later be the transition kernels at integer times. -/
theorem invariant_eq_of_kernel_integral_tendsto
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [HasOuterApproxClosed E] (K : ℕ → Kernel E E) [∀ n, IsMarkovKernel (K n)]
    (π ρ : Measure E) [IsProbabilityMeasure π] [IsProbabilityMeasure ρ]
    (hinv : ∀ n, (K n).Invariant π)
    (hlim : ∀ (x : E) (f : E →ᵇ ℝ),
      Tendsto (fun n => ∫ y, f y ∂K n x) atTop (𝓝 (∫ y, f y ∂ρ))) :
    π = ρ := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hmix (n : ℕ) : (∫ x, ∫ y, f y ∂K n x ∂π) = ∫ y, f y ∂π := by
    have hi : Integrable f ((K n ∘ₖ Kernel.const Unit π) ()) := by
      change Integrable f (π.bind (K n))
      rw [hinv n]
      exact f.integrable π
    have hh := Kernel.integral_comp hi
    change (∫ y, f y ∂π.bind (K n)) = ∫ x, ∫ y, f y ∂K n x ∂π at hh
    rw [hinv n] at hh
    exact hh.symm
  have ht := tendsto_integral_of_dominated_convergence (μ := π)
    (F := fun n x => ∫ y, f y ∂K n x) (f := fun _ => ∫ y, f y ∂ρ)
    (fun _ => ‖f‖)
    (fun n => (f.continuous.measurable.stronglyMeasurable.integral_kernel).aestronglyMeasurable)
    (integrable_const ‖f‖)
    (fun n => Eventually.of_forall fun x => f.norm_integral_le_norm (K n x))
    (Eventually.of_forall fun x => hlim x f)
  simp only [hmix, integral_const, probReal_univ, one_smul] at ht
  exact tendsto_nhds_unique tendsto_const_nhds ht

end MatrixBougerol
