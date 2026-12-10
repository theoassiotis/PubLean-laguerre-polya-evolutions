module

public import LaguerreEvolution.Internal.JacobiSourceMarkovKernel
public import LaguerreEvolution.Internal.DixonAndersonOrderedKernel
public import LaguerreEvolution.Internal.JacobiDegreeFlowLink
import Mathlib.Tactic

/-! Source Theorem 1.1 equation (8), as equality of actual Markov kernels.
All upper initial states belong to the weak ordered closed cube. -/
@[expose] public section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace LaguerreGeneral.Internal

lemma jacobi_source_kernel_intertwining
    {Ω Ψ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ψ]
    {P : Measure Ω} {Q : Measure Ψ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (n : ℕ) (D : JacobiSourceBrownianBasis n Ω P)
    (E : JacobiSourceBrownianBasis (n+1) Ψ Q)
    (a b θ : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hθ : (1/2 : ℝ) ≤ θ) (T : ℝ≥0) :
    dixonAndersonOrderedKernel n θ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) hθ) ∘ₖ
      jacobiSourceTransitionKernel E (a-1) (b-1) θ (sub_nonneg.mpr ha) (sub_nonneg.mpr hb) hθ T =
    jacobiSourceTransitionKernel D a b θ (le_trans (by norm_num : (0 : ℝ) ≤ 1) ha)
      (le_trans (by norm_num : (0 : ℝ) ≤ 1) hb) hθ T ∘ₖ
      dixonAndersonOrderedKernel n θ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) hθ) := by
  apply Kernel.ext
  intro x
  apply orderedCube_measure_eq_of_symmetric_moments n
  intro p hp
  let q : symmetricDegreeSubmodule n p.totalDegree :=
    ⟨p, (mem_symmetricDegreeSubmodule n p.totalDegree p).mpr ⟨hp, le_rfl⟩⟩
  change (∫ y : orderedUnitCube n, MvPolynomial.eval y.val q.val ∂_) =
    ∫ y : orderedUnitCube n, MvPolynomial.eval y.val q.val ∂_
  rw [Kernel.integral_comp (integrable_orderedPolynomialEval n q.val _),
    Kernel.integral_comp (integrable_orderedPolynomialEval n q.val _)]
  simp_rw [dixonAndersonOrderedKernel_moment, jacobiSourceTransitionKernel_moment]
  rw [dixonAndersonOrderedKernel_moment]
  exact congrArg (fun r : symmetricDegreeSubmodule (n+1) p.totalDegree => MvPolynomial.eval x.val r.val)
    (jacobi_degree_flow_link n p.totalDegree θ
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) hθ) a b q (T : ℝ)).symm

end LaguerreGeneral.Internal
