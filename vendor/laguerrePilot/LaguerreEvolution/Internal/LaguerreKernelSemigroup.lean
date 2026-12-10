module

public import LaguerreEvolution.Internal.NonnegativePolynomialKernelComposition
public import LaguerreEvolution.Internal.DegreeFlowSemigroup
public import LaguerreEvolution.Internal.MomentExponentialTransfer
import Mathlib.Tactic

/-! Semigroup polynomial moments of actual unbounded probability kernels.
Mixture integrability is produced from actual polynomial fiber moments. -/
@[expose] public section
open Set MeasureTheory ProbabilityTheory MvPolynomial
open scoped NNReal BigOperators
namespace LaguerreGeneral.Internal

lemma nonnegative_polynomial_moment_kernel_comp_integrable
    (n : ℕ) (A : ∀ k, Module.End ℝ (symmetricDegreeSubmodule n k))
    (K : ℝ≥0 → Kernel (orderedNonnegativeChamber n) (orderedNonnegativeChamber n))
    [hK : ∀ T, IsMarkovKernel (K T)]
    (hi : ∀ T x (p : MvPolynomial (Fin n) ℝ), Integrable (fun y => eval y.val p) (K T x))
    (hm : ∀ T x k (p : symmetricDegreeSubmodule n k),
      (∫ y,eval y.val p.val ∂K T x) =
        eval x.val (degreeLinearFlow n k (A k) p (T : ℝ)).val)
    (s t : ℝ≥0) (x : orderedNonnegativeChamber n) (p : MvPolynomial (Fin n) ℝ) :
    Integrable (fun y => eval y.val p) ((K t ∘ₖ K s) x) := by
  apply integrable_polynomial_kernel_comp n n (K t) (K s) x (hi t) (hi s x) ?_ p
  intro q hq
  let r : symmetricDegreeSubmodule n q.totalDegree :=
    ⟨q,(mem_symmetricDegreeSubmodule n q.totalDegree q).mpr ⟨hq,le_rfl⟩⟩
  exact ⟨(degreeLinearFlow n q.totalDegree (A q.totalDegree) r (t : ℝ)).val,
    fun y => hm t y q.totalDegree r⟩

lemma nonnegative_polynomial_moment_kernel_comp_moment
    (n : ℕ) (A : ∀ k, Module.End ℝ (symmetricDegreeSubmodule n k))
    (K : ℝ≥0 → Kernel (orderedNonnegativeChamber n) (orderedNonnegativeChamber n))
    [hK : ∀ T, IsMarkovKernel (K T)]
    (hi : ∀ T x (p : MvPolynomial (Fin n) ℝ), Integrable (fun y => eval y.val p) (K T x))
    (hm : ∀ T x k (p : symmetricDegreeSubmodule n k),
      (∫ y,eval y.val p.val ∂K T x) =
        eval x.val (degreeLinearFlow n k (A k) p (T : ℝ)).val)
    (s t : ℝ≥0) (x : orderedNonnegativeChamber n)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) :
    (∫ y,eval y.val p ∂K (s+t) x) = ∫ y,eval y.val p ∂(K t ∘ₖ K s) x := by
  let q : symmetricDegreeSubmodule n p.totalDegree :=
    ⟨p,(mem_symmetricDegreeSubmodule n p.totalDegree p).mpr ⟨hp,le_rfl⟩⟩
  rw [Kernel.integral_comp (nonnegative_polynomial_moment_kernel_comp_integrable n A K hi hm s t x p)]
  change (∫ y,eval y.val q.val ∂K (s+t) x) =
    ∫ y,(∫ z,eval z.val q.val ∂K t y) ∂K s x
  simp_rw [hm]
  rw [NNReal.coe_add,degreeLinearFlow_add]

lemma nonnegative_polynomial_moment_kernel_semigroup
    (n : ℕ) (A : ∀ k, Module.End ℝ (symmetricDegreeSubmodule n k))
    (K : ℝ≥0 → Kernel (orderedNonnegativeChamber n) (orderedNonnegativeChamber n))
    [hK : ∀ T, IsMarkovKernel (K T)]
    (hi : ∀ T x (p : MvPolynomial (Fin n) ℝ), Integrable (fun y => eval y.val p) (K T x))
    (hm : ∀ T x k (p : symmetricDegreeSubmodule n k),
      (∫ y,eval y.val p.val ∂K T x) =
        eval x.val (degreeLinearFlow n k (A k) p (T : ℝ)).val)
    (he : ∀ T x, ∃ ε : ℝ, 0 < ε ∧
      Integrable (fun y => Real.exp (ε*∑ i,y.val i)) (K T x))
    (s t : ℝ≥0) : K (s+t)=K t ∘ₖ K s := by
  apply Kernel.ext
  intro x
  obtain ⟨ε,hε,hExp⟩ := he (s+t) x
  apply orderedNonnegativeChamber_measure_eq_of_symmetric_moments_one_exp n
    (K (s+t) x) ((K t ∘ₖ K s) x) ε hε hExp
  · intro k
    simpa only [eval_trace_power] using
      nonnegative_polynomial_moment_kernel_comp_integrable n A K hi hm s t x
        ((psum (Fin n) ℝ 1)^k)
  · exact nonnegative_polynomial_moment_kernel_comp_moment n A K hi hm s t x

end LaguerreGeneral.Internal
