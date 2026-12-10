module

public import LaguerreEvolution.Internal.DixonAndersonKernel
public import LaguerreEvolution.Internal.DixonAndersonInitialMoments
public import LaguerreEvolution.Internal.OrderedMomentDeterminacy
import Mathlib.Tactic

/-! Actual mixtures of the literal strict-upper Dixon–Anderson kernel,
their integrable polynomial moments, and the ambient law-comparison step. -/

public section

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace LaguerreGeneral.Internal

lemma dixonAndersonCubeKernel_integral_comp (n : ℕ) (θ : ℝ)
    (μ : Measure (strictOrderedUnitCube (n + 1))) (f : (Fin n → ℝ) → ℝ)
    (hf : Integrable f (dixonAndersonCubeKernel n θ ∘ₘ μ)) :
    Integrable (fun x => ∫ y, f y ∂dixonAndersonMeasureExpr n θ x.val) μ ∧
      (∫ y, f y ∂(dixonAndersonCubeKernel n θ ∘ₘ μ)) =
        ∫ x, ∫ y, f y ∂dixonAndersonMeasureExpr n θ x.val ∂μ := by
  have hic : Integrable f ((dixonAndersonCubeKernel n θ ∘ₖ Kernel.const Unit μ) ()) := by
    simpa only [← Measure.comp_eq_comp_const_apply] using hf
  refine ⟨hic.integral_comp, ?_⟩
  simpa only [← Measure.comp_eq_comp_const_apply, Kernel.const_apply,
    dixonAndersonCubeKernel_apply] using Kernel.integral_comp hic

lemma dixonAndersonCubeKernel_comp_ae_orderedCube (n : ℕ) (θ : ℝ)
    (μ : Measure (strictOrderedUnitCube (n + 1))) :
    ∀ᵐ y ∂(dixonAndersonCubeKernel n θ ∘ₘ μ), y ∈ orderedUnitCube n := by
  exact Measure.ae_comp_of_ae_ae (isClosed_orderedUnitCube n).measurableSet
    (Filter.Eventually.of_forall (dixonAndersonCubeKernel_ae_orderedCube n θ))

lemma dixonAndersonCubeKernel_comp_polynomial_integral (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (μ : Measure (strictOrderedUnitCube (n + 1))) [IsFiniteMeasure μ]
    (p : MvPolynomial (Fin n) ℝ) :
    Integrable (fun y => MvPolynomial.eval y p) (dixonAndersonCubeKernel n θ ∘ₘ μ) ∧
      Integrable (fun x => ∫ y, MvPolynomial.eval y p ∂dixonAndersonMeasureExpr n θ x.val) μ ∧
      (∫ y, MvPolynomial.eval y p ∂(dixonAndersonCubeKernel n θ ∘ₘ μ)) =
        ∫ x, ∫ y, MvPolynomial.eval y p ∂dixonAndersonMeasureExpr n θ x.val ∂μ := by
  let := dixonAndersonCubeKernel_isMarkov n θ hθ
  have hi := integrable_eval_of_ae_unitCube n (dixonAndersonCubeKernel n θ ∘ₘ μ)
    ((dixonAndersonCubeKernel_comp_ae_orderedCube n θ μ).mono fun _ h => h.2) p
  exact ⟨hi, dixonAndersonCubeKernel_integral_comp n θ μ _ hi⟩

lemma dixonAndersonCubeKernel_comp_symmetric_moment (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (μ : Measure (strictOrderedUnitCube (n + 1))) [IsFiniteMeasure μ]
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) :
    (∫ y, MvPolynomial.eval y p ∂(dixonAndersonCubeKernel n θ ∘ₘ μ)) =
      ∫ x, MvPolynomial.eval x.val (linkPolynomialRepresentative n θ hθ p hp) ∂μ := by
  rw [(dixonAndersonCubeKernel_comp_polynomial_integral n θ hθ μ p).2.2]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x =>
    (linkPolynomialRepresentative_spec n θ hθ p hp).2.2 x.val x.property.1

lemma strictOrderedUnitCube_comap_isProbability (n : ℕ)
    (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ∈ strictOrderedUnitCube n) :
    IsProbabilityMeasure (μ.comap (Subtype.val : strictOrderedUnitCube n → Fin n → ℝ)) := by
  apply (MeasurableEmbedding.subtype_coe (measurableSet_strictOrderedUnitCube n)).isProbabilityMeasure_comap
  simpa only [Subtype.range_coe] using hμ

lemma dixonAndersonCubeKernel_comp_comap_apply (n : ℕ) (θ : ℝ)
    (μ : Measure (Fin (n + 1) → ℝ))
    (hμ : ∀ᵐ x ∂μ, x ∈ strictOrderedUnitCube (n + 1))
    (s : Set (Fin n → ℝ)) (hs : MeasurableSet s) :
    (dixonAndersonCubeKernel n θ ∘ₘ μ.comap Subtype.val) s =
      ∫⁻ x, dixonAndersonMeasureExpr n θ x s ∂μ := by
  rw [Measure.bind_apply hs (dixonAndersonCubeKernel n θ).aemeasurable]
  change (∫⁻ x : strictOrderedUnitCube (n + 1),
    dixonAndersonMeasureExpr n θ x.val s ∂μ.comap Subtype.val) = _
  rw [lintegral_subtype_comap (measurableSet_strictOrderedUnitCube (n + 1))
      (fun x => dixonAndersonMeasureExpr n θ x s),
    Measure.restrict_eq_self_of_ae_mem hμ]

lemma dixonAndersonCubeKernel_comp_comap_symmetric_moment (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (μ : Measure (Fin (n + 1) → ℝ)) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ∈ strictOrderedUnitCube (n + 1))
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) :
    (∫ y, MvPolynomial.eval y p ∂(dixonAndersonCubeKernel n θ ∘ₘ μ.comap Subtype.val)) =
      ∫ x, MvPolynomial.eval x (linkPolynomialRepresentative n θ hθ p hp) ∂μ := by
  rw [dixonAndersonCubeKernel_comp_symmetric_moment n θ hθ _ p hp,
    integral_subtype_comap (measurableSet_strictOrderedUnitCube (n + 1))
      (fun x => MvPolynomial.eval x (linkPolynomialRepresentative n θ hθ p hp)),
    Measure.restrict_eq_self_of_ae_mem hμ]

lemma measure_eq_dixonAndersonCubeKernel_comp_of_symmetric_moments
    (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (μ : Measure (Fin (n + 1) → ℝ)) (ν : Measure (Fin n → ℝ))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ x ∂μ, x ∈ strictOrderedUnitCube (n + 1))
    (hν : ∀ᵐ y ∂ν, y ∈ orderedUnitCube n)
    (h : ∀ p : MvPolynomial (Fin n) ℝ, ∀ hp : p.IsSymmetric,
      (∫ y, MvPolynomial.eval y p ∂ν) =
        ∫ x, MvPolynomial.eval x (linkPolynomialRepresentative n θ hθ p hp) ∂μ) :
    ν = dixonAndersonCubeKernel n θ ∘ₘ μ.comap Subtype.val := by
  let := dixonAndersonCubeKernel_isMarkov n θ hθ
  apply measure_eq_of_ae_orderedCube_symmetric_moments n ν _ hν
    (dixonAndersonCubeKernel_comp_ae_orderedCube n θ _)
  intro p hp
  rw [dixonAndersonCubeKernel_comp_comap_symmetric_moment n θ hθ μ hμ p hp]
  exact h p hp

end LaguerreGeneral.Internal
