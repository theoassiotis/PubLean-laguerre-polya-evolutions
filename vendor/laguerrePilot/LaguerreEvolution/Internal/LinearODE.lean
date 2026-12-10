module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic

@[expose] public section

namespace LaguerreGeneral.Internal

/-- The actual exponential solution of a continuous linear ODE. -/
noncomputable def linearExponentialFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (v : E) : ℝ → E :=
  fun t => NormedSpace.exp (t • A) v

lemma linearExponentialFlow_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (v : E) : linearExponentialFlow A v 0 = v := by
  simp only [linearExponentialFlow, zero_smul, NormedSpace.exp_zero, one_apply_eq_self]

set_option backward.isDefEq.respectTransparency false in
lemma hasDerivAt_linearExponentialFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (v : E) (t : ℝ) :
    HasDerivAt (linearExponentialFlow A v) (A (linearExponentialFlow A v t)) t := by
  unfold linearExponentialFlow
  have h := hasDerivAt_exp_smul_const' A t
  simpa only [mul_apply_eq_comp, Function.comp_def, ContinuousLinearMap.apply_apply] using
    ((ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp_hasDerivAt t h)

lemma linearODE_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (f g : ℝ → E)
    (hf : ∀ t, HasDerivAt f (A (f t)) t) (hg : ∀ t, HasDerivAt g (A (g t)) t)
    (h0 : f 0 = g 0) : f = g := by
  exact ODE_solution_unique_univ (v := fun _ z => A z) (s := fun _ => Set.univ)
    (fun _ => A.lipschitzWith.lipschitzOnWith) (fun t => ⟨hf t, Set.mem_univ _⟩)
    (fun t => ⟨hg t, Set.mem_univ _⟩) h0

lemma linearExponentialFlow_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (v : E) (g : ℝ → E) (h0 : g 0 = v)
    (hg : ∀ t, HasDerivAt g (A (g t)) t) : g = linearExponentialFlow A v :=
  linearODE_unique A g (linearExponentialFlow A v) hg (hasDerivAt_linearExponentialFlow A v)
    (h0.trans (linearExponentialFlow_zero A v).symm)

end LaguerreGeneral.Internal
