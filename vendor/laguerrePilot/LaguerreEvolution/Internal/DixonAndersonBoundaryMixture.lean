module

public import LaguerreEvolution.Internal.DixonAndersonBoundaryKernel
public import LaguerreEvolution.Internal.DixonAndersonInitialMoments
public import LaguerreEvolution.Internal.OrderedMomentDeterminacy
import Mathlib.Tactic

/-! Actual mixtures of the characterized weak-upper Dixon–Anderson kernel,
their integrable polynomial moments, and the ambient law-comparison step. -/

public section

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace LaguerreGeneral.Internal

lemma dixonAndersonBoundaryKernel_integral_comp (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (μ : Measure (orderedUnitCube (n + 1))) (f : (Fin n → ℝ) → ℝ)
    (hf : Integrable f (dixonAndersonBoundaryKernel n θ hθ ∘ₘ μ)) :
    Integrable (fun x => ∫ y, f y ∂dixonAndersonBoundaryKernel n θ hθ x) μ ∧
      (∫ y, f y ∂(dixonAndersonBoundaryKernel n θ hθ ∘ₘ μ)) =
        ∫ x, ∫ y, f y ∂dixonAndersonBoundaryKernel n θ hθ x ∂μ := by
  have hic : Integrable f ((dixonAndersonBoundaryKernel n θ hθ ∘ₖ Kernel.const Unit μ) ()) := by
    simpa only [← Measure.comp_eq_comp_const_apply] using hf
  refine ⟨hic.integral_comp, ?_⟩
  simpa only [← Measure.comp_eq_comp_const_apply, Kernel.const_apply,
    dixonAndersonBoundaryKernel_apply] using Kernel.integral_comp hic

lemma dixonAndersonBoundaryKernel_comp_ae_orderedCube (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (μ : Measure (orderedUnitCube (n + 1))) :
    ∀ᵐ y ∂(dixonAndersonBoundaryKernel n θ hθ ∘ₘ μ), y ∈ orderedUnitCube n := by
  exact Measure.ae_comp_of_ae_ae (isClosed_orderedUnitCube n).measurableSet
    (Filter.Eventually.of_forall (dixonAndersonBoundaryKernel_ae_orderedCube n θ hθ))

lemma dixonAndersonBoundaryKernel_comp_polynomial_integral (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (μ : Measure (orderedUnitCube (n + 1))) [IsFiniteMeasure μ]
    (p : MvPolynomial (Fin n) ℝ) :
    Integrable (fun y => MvPolynomial.eval y p) (dixonAndersonBoundaryKernel n θ hθ ∘ₘ μ) ∧
      Integrable (fun x => ∫ y, MvPolynomial.eval y p ∂dixonAndersonBoundaryKernel n θ hθ x) μ ∧
      (∫ y, MvPolynomial.eval y p ∂(dixonAndersonBoundaryKernel n θ hθ ∘ₘ μ)) =
        ∫ x, ∫ y, MvPolynomial.eval y p ∂dixonAndersonBoundaryKernel n θ hθ x ∂μ := by
  let := dixonAndersonBoundaryKernel_isMarkov n θ hθ
  have hi := integrable_eval_of_ae_unitCube n (dixonAndersonBoundaryKernel n θ hθ ∘ₘ μ)
    ((dixonAndersonBoundaryKernel_comp_ae_orderedCube n θ hθ μ).mono fun _ h => h.2) p
  exact ⟨hi, dixonAndersonBoundaryKernel_integral_comp n θ hθ μ _ hi⟩

lemma dixonAndersonBoundaryKernel_comp_symmetric_moment (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (μ : Measure (orderedUnitCube (n + 1))) [IsFiniteMeasure μ]
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) :
    (∫ y, MvPolynomial.eval y p ∂(dixonAndersonBoundaryKernel n θ hθ ∘ₘ μ)) =
      ∫ x, MvPolynomial.eval x.val (linkPolynomialRepresentative n θ hθ p hp) ∂μ := by
  rw [(dixonAndersonBoundaryKernel_comp_polynomial_integral n θ hθ μ p).2.2]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x =>
    (dixonAndersonBoundaryKernel_polynomial_integral n θ hθ x p hp).2

lemma orderedUnitCube_comap_isProbability (n : ℕ)
    (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ∈ orderedUnitCube n) :
    IsProbabilityMeasure (μ.comap (Subtype.val : orderedUnitCube n → Fin n → ℝ)) := by
  apply (MeasurableEmbedding.subtype_coe ((isClosed_orderedUnitCube n).measurableSet)).isProbabilityMeasure_comap
  simpa only [Subtype.range_coe] using hμ

lemma dixonAndersonBoundaryKernel_comp_comap_apply (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (μ : Measure (Fin (n + 1) → ℝ)) (s : Set (Fin n → ℝ)) (hs : MeasurableSet s) :
    (dixonAndersonBoundaryKernel n θ hθ ∘ₘ μ.comap Subtype.val) s =
      ∫⁻ x : orderedUnitCube (n + 1), dixonAndersonBoundaryKernel n θ hθ x s ∂μ.comap Subtype.val := by
  exact Measure.bind_apply hs (dixonAndersonBoundaryKernel n θ hθ).aemeasurable

lemma dixonAndersonBoundaryKernel_comp_comap_mass (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (μ : Measure (Fin (n + 1) → ℝ))
    (hμ : ∀ᵐ x ∂μ, x ∈ orderedUnitCube (n + 1)) :
    (dixonAndersonBoundaryKernel n θ hθ ∘ₘ μ.comap Subtype.val) Set.univ = μ Set.univ := by
  rw [Measure.comp_apply_univ]
  have heq : (μ.comap (Subtype.val : orderedUnitCube (n + 1) → Fin (n + 1) → ℝ)).map Subtype.val = μ := by
    rw [map_comap_subtype_coe (isClosed_orderedUnitCube (n + 1)).measurableSet,
      Measure.restrict_eq_self_of_ae_mem hμ]
  have hm := congrArg (fun m : Measure (Fin (n + 1) → ℝ) => m Set.univ) heq
  simpa only [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ] using hm

lemma dixonAndersonBoundaryKernel_comp_comap_symmetric_moment (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (μ : Measure (Fin (n + 1) → ℝ)) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ∈ orderedUnitCube (n + 1))
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) :
    (∫ y, MvPolynomial.eval y p ∂(dixonAndersonBoundaryKernel n θ hθ ∘ₘ μ.comap Subtype.val)) =
      ∫ x, MvPolynomial.eval x (linkPolynomialRepresentative n θ hθ p hp) ∂μ := by
  rw [dixonAndersonBoundaryKernel_comp_symmetric_moment n θ hθ _ p hp,
    integral_subtype_comap ((isClosed_orderedUnitCube (n + 1)).measurableSet)
      (fun x => MvPolynomial.eval x (linkPolynomialRepresentative n θ hθ p hp)),
    Measure.restrict_eq_self_of_ae_mem hμ]

lemma measure_eq_dixonAndersonBoundaryKernel_comp_of_symmetric_moments
    (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (μ : Measure (Fin (n + 1) → ℝ)) (ν : Measure (Fin n → ℝ))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ x ∂μ, x ∈ orderedUnitCube (n + 1))
    (hν : ∀ᵐ y ∂ν, y ∈ orderedUnitCube n)
    (h : ∀ p : MvPolynomial (Fin n) ℝ, ∀ hp : p.IsSymmetric,
      (∫ y, MvPolynomial.eval y p ∂ν) =
        ∫ x, MvPolynomial.eval x (linkPolynomialRepresentative n θ hθ p hp) ∂μ) :
    ν = dixonAndersonBoundaryKernel n θ hθ ∘ₘ μ.comap Subtype.val := by
  let := dixonAndersonBoundaryKernel_isMarkov n θ hθ
  apply measure_eq_of_ae_orderedCube_symmetric_moments n ν _ hν
    (dixonAndersonBoundaryKernel_comp_ae_orderedCube n θ hθ _)
  intro p hp
  rw [dixonAndersonBoundaryKernel_comp_comap_symmetric_moment n θ hθ μ hμ p hp]
  exact h p hp

end LaguerreGeneral.Internal
