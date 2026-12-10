module

public import LaguerreEvolution.Internal.OrderedNonnegativeMomentDeterminacy
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Tactic

/-! Polynomial integrability for actual unbounded kernel mixtures, produced
from polynomial fiber moments and polynomial integrability of the outer law. -/
@[expose] public section
open Set MeasureTheory ProbabilityTheory MvPolynomial
open scoped BigOperators
namespace LaguerreGeneral.Internal

lemma integrable_polynomial_kernel_comp {α : Type*} [MeasurableSpace α]
    (m n : ℕ) (η : Kernel (orderedNonnegativeChamber m) (orderedNonnegativeChamber n))
    (κ : Kernel α (orderedNonnegativeChamber m)) [IsSFiniteKernel η] [IsSFiniteKernel κ]
    (x : α)
    (hη : ∀ y (p : MvPolynomial (Fin n) ℝ), Integrable (fun z => eval z.val p) (η y))
    (hκ : ∀ p : MvPolynomial (Fin m) ℝ, Integrable (fun y => eval y.val p) (κ x))
    (hm : ∀ (p : MvPolynomial (Fin n) ℝ), p.IsSymmetric →
      ∃ q : MvPolynomial (Fin m) ℝ, ∀ y,
        (∫ z, eval z.val p ∂η y) = eval y.val q)
    (p : MvPolynomial (Fin n) ℝ) :
    Integrable (fun z => eval z.val p) ((η ∘ₖ κ) x) := by
  classical
  let f : orderedNonnegativeChamber n → ℝ := fun z => eval z.val p
  have hfm : StronglyMeasurable f := (p.continuous_eval.comp continuous_subtype_val).stronglyMeasurable
  apply (ProbabilityTheory.integrable_comp_iff hfm.aestronglyMeasurable).mpr
  refine ⟨Filter.Eventually.of_forall fun y => hη y p,?_⟩
  obtain ⟨C,hC,k,hbound⟩ := polynomial_bound_by_one_add_trace n p
  let r : MvPolynomial (Fin n) ℝ := (1+psum (Fin n) ℝ 1)^k
  have hr : r.IsSymmetric := by
    intro σ
    simp only [r,map_pow,map_add,map_one,rename_psum]
  obtain ⟨q,hq⟩ := hm r hr
  have hreval (z : orderedNonnegativeChamber n) : eval z.val r=(1+∑ i,z.val i)^k := by
    simp only [r,map_pow,map_add,map_one,psum_one,map_sum,eval_X]
  have hle (y : orderedNonnegativeChamber m) :
      (∫ z, ‖f z‖ ∂η y) ≤ C*‖eval y.val q‖ := by
    calc
      _ ≤ ∫ z, C*eval z.val r ∂η y := by
        apply integral_mono (hη y p).norm ((hη y r).const_mul C)
        intro z
        dsimp only
        rw [hreval]
        exact hbound z.val z.property.2
      _ = C*eval y.val q := by rw [integral_const_mul,hq]
      _ ≤ C*‖eval y.val q‖ := mul_le_mul_of_nonneg_left (le_abs_self _) hC
  apply (((hκ q).norm).const_mul C).mono'
    (hfm.norm.integral_kernel.aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun y => by
    rw [Real.norm_of_nonneg (integral_nonneg fun z => norm_nonneg (f z))]
    exact hle y

lemma integrable_polynomial_measure_comp
    (m n : ℕ) (η : Kernel (orderedNonnegativeChamber m) (orderedNonnegativeChamber n))
    [IsSFiniteKernel η] (μ : Measure (orderedNonnegativeChamber m)) [SFinite μ]
    (hη : ∀ y (p : MvPolynomial (Fin n) ℝ), Integrable (fun z => eval z.val p) (η y))
    (hμ : ∀ p : MvPolynomial (Fin m) ℝ, Integrable (fun y => eval y.val p) μ)
    (hm : ∀ (p : MvPolynomial (Fin n) ℝ), p.IsSymmetric →
      ∃ q : MvPolynomial (Fin m) ℝ, ∀ y,
        (∫ z, eval z.val p ∂η y) = eval y.val q)
    (p : MvPolynomial (Fin n) ℝ) :
    Integrable (fun z => eval z.val p) (η ∘ₘ μ) := by
  rw [Measure.comp_eq_comp_const_apply]
  exact integrable_polynomial_kernel_comp m n η (Kernel.const Unit μ) () hη hμ hm p

lemma polynomial_measure_comp_integral
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (η : Kernel α β) [IsSFiniteKernel η] (μ : Measure α) (f : β → ℝ)
    (hf : Integrable f (η ∘ₘ μ)) :
    Integrable (fun y => ∫ z,f z ∂η y) μ ∧
      (∫ z,f z ∂(η ∘ₘ μ)) = ∫ y,∫ z,f z ∂η y ∂μ := by
  have hi : Integrable f ((η ∘ₖ Kernel.const Unit μ) ()) := by
    simpa only [← Measure.comp_eq_comp_const_apply] using hf
  exact ⟨hi.integral_comp,by
    simpa only [← Measure.comp_eq_comp_const_apply,Kernel.const_apply] using Kernel.integral_comp hi⟩

end LaguerreGeneral.Internal
