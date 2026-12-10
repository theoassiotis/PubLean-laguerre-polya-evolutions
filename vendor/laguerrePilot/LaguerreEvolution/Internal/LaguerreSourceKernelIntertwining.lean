module

public import LaguerreEvolution.Internal.LaguerreSourceKernelSemigroup
public import LaguerreEvolution.Internal.DixonAndersonNonnegativeExponentialMixture
public import LaguerreEvolution.Internal.LaguerreDegreeFlowLink
import Mathlib.Tactic

/-! Source Theorem 1.1 equation (7), as equality of actual Markov kernels
on the entire weak ordered nonnegative chambers. -/
@[expose] public section
open Set MeasureTheory ProbabilityTheory MvPolynomial
open scoped NNReal BigOperators
namespace LaguerreGeneral.Internal

lemma laguerre_source_kernel_intertwining
    {Ω Ψ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ψ]
    {P : Measure Ω} {Q : Measure Ψ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (n : ℕ) (D : SourceBrownianBasis n Ω P)
    (E : SourceBrownianBasis (n+1) Ψ Q)
    (d θ : ℝ) (hd : 2 ≤ d) (hθ : (1/2 : ℝ) ≤ θ) (T : ℝ≥0) :
    dixonAndersonNonnegativeOrderedKernel n θ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) hθ) ∘ₖ
      laguerreSourceTransitionKernel E (d-2) θ (sub_nonneg.mpr hd) hθ T =
    laguerreSourceTransitionKernel D d θ (le_trans (by norm_num : (0 : ℝ) ≤ 2) hd) hθ T ∘ₖ
      dixonAndersonNonnegativeOrderedKernel n θ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) hθ) := by
  let hθp : 0 < θ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) hθ
  let hd0 : 0 ≤ d := le_trans (by norm_num : (0 : ℝ) ≤ 2) hd
  let Λ := dixonAndersonNonnegativeOrderedKernel n θ hθp
  let K := laguerreSourceTransitionKernel D d θ hd0 hθ T
  let H := laguerreSourceTransitionKernel E (d-2) θ (sub_nonneg.mpr hd) hθ T
  have hΛ : ∀ x (p : MvPolynomial (Fin n) ℝ),
      Integrable (fun y => eval y.val p) (Λ x) := fun x p =>
    dixonAndersonNonnegativeOrderedKernel_integrable_continuous n θ hθp _
      (p.continuous_eval.comp continuous_subtype_val) x
  have hK := laguerreSourceTransitionKernel_polynomial_integrable D d θ hd0 hθ T
  have hH := laguerreSourceTransitionKernel_polynomial_integrable E (d-2) θ (sub_nonneg.mpr hd) hθ T
  have hmΛ : ∀ p : MvPolynomial (Fin n) ℝ, p.IsSymmetric →
      ∃ q : MvPolynomial (Fin (n+1)) ℝ, ∀ x, (∫ y,eval y.val p ∂Λ x)=eval x.val q := by
    intro p hp
    let q : symmetricDegreeSubmodule n p.totalDegree :=
      ⟨p,(mem_symmetricDegreeSubmodule n p.totalDegree p).mpr ⟨hp,le_rfl⟩⟩
    exact ⟨(linkDegreeLinearMap n p.totalDegree θ hθp q).val,
      fun x => dixonAndersonNonnegativeOrderedKernel_moment n θ hθp x p.totalDegree q⟩
  have hmK : ∀ p : MvPolynomial (Fin n) ℝ, p.IsSymmetric →
      ∃ q : MvPolynomial (Fin n) ℝ, ∀ x, (∫ y,eval y.val p ∂K x)=eval x.val q := by
    intro p hp
    let q : symmetricDegreeSubmodule n p.totalDegree :=
      ⟨p,(mem_symmetricDegreeSubmodule n p.totalDegree p).mpr ⟨hp,le_rfl⟩⟩
    exact ⟨(degreeLinearFlow n p.totalDegree (laguerreDegreeLinearMap n p.totalDegree d θ) q (T : ℝ)).val,
      fun x => laguerreSourceTransitionKernel_moment D d θ hd0 hθ T x p.totalDegree q⟩
  apply Kernel.ext
  intro x
  have hiL := integrable_polynomial_kernel_comp (n+1) n Λ H x hΛ (hH x) hmΛ
  have hiR := integrable_polynomial_kernel_comp n n K Λ x hK (hΛ x) hmK
  obtain ⟨ε,hε,hExp⟩ := laguerreSourceTransitionKernel_exponential_integrable E
    (d-2) θ (sub_nonneg.mpr hd) hθ T x
  have hExpL := dixonAndersonNonnegativeOrderedKernel_comp_exp_trace_integrable
    n θ hθp H x ε hε.le hExp
  apply orderedNonnegativeChamber_measure_eq_of_symmetric_moments_one_exp n
    ((Λ ∘ₖ H) x) ((K ∘ₖ Λ) x) ε hε hExpL
  · intro k
    simpa only [eval_trace_power] using hiR ((psum (Fin n) ℝ 1)^k)
  · intro p hp
    let q : symmetricDegreeSubmodule n p.totalDegree :=
      ⟨p,(mem_symmetricDegreeSubmodule n p.totalDegree p).mpr ⟨hp,le_rfl⟩⟩
    change (∫ y : orderedNonnegativeChamber n,eval y.val q.val ∂_) =
      ∫ y : orderedNonnegativeChamber n,eval y.val q.val ∂_
    rw [Kernel.integral_comp (hiL p),Kernel.integral_comp (hiR p)]
    change (∫ y,(∫ z,eval z.val q.val ∂dixonAndersonNonnegativeOrderedKernel n θ hθp y)
      ∂laguerreSourceTransitionKernel E (d-2) θ (sub_nonneg.mpr hd) hθ T x) =
      ∫ y,(∫ z,eval z.val q.val ∂laguerreSourceTransitionKernel D d θ hd0 hθ T y)
        ∂dixonAndersonNonnegativeOrderedKernel n θ hθp x
    simp_rw [dixonAndersonNonnegativeOrderedKernel_moment,laguerreSourceTransitionKernel_moment]
    rw [dixonAndersonNonnegativeOrderedKernel_moment]
    exact congrArg (fun r : symmetricDegreeSubmodule (n+1) p.totalDegree => eval x.val r.val)
      (laguerre_degree_flow_link n p.totalDegree θ hθp d q (T : ℝ)).symm

end LaguerreGeneral.Internal
