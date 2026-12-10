module

public import LaguerreEvolution.Internal.DixonAndersonNonnegativeMoments
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Tactic

/-! Actual exponential integrability of unbounded Dixon–Anderson mixtures,
from the interlacing trace bound and an integrable upper trace exponential. -/
@[expose] public section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace LaguerreGeneral.Internal

lemma dixonAndersonNonnegativeOrderedKernel_comp_exp_trace_integrable
    {α : Type*} [MeasurableSpace α]
    (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (κ : Kernel α (orderedNonnegativeChamber (n+1))) [IsSFiniteKernel κ]
    (x : α) (ε : ℝ) (hε : 0 ≤ ε)
    (hi : Integrable (fun y => Real.exp (ε * laguerreTrace (n+1) y.val)) (κ x)) :
    Integrable (fun y => Real.exp (ε * laguerreTrace n y.val))
      ((dixonAndersonNonnegativeOrderedKernel n θ hθ ∘ₖ κ) x) := by
  let f : orderedNonnegativeChamber n → ℝ :=
    fun y => Real.exp (ε * laguerreTrace n y.val)
  have hfm : StronglyMeasurable f := by
    apply Continuous.stronglyMeasurable
    dsimp only [f, laguerreTrace]
    fun_prop
  apply (ProbabilityTheory.integrable_comp_iff hfm.aestronglyMeasurable).mpr
  refine ⟨Filter.Eventually.of_forall fun y =>
    (dixonAndersonNonnegativeOrderedKernel_exp_trace_bound n θ hθ y ε hε).1, ?_⟩
  apply hi.mono' (hfm.norm.integral_kernel.aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro y
  rw [Real.norm_of_nonneg (integral_nonneg fun z => norm_nonneg (f z))]
  simp only [f, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact (dixonAndersonNonnegativeOrderedKernel_exp_trace_bound n θ hθ y ε hε).2

end LaguerreGeneral.Internal
