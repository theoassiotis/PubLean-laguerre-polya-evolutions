module

public import LaguerreEvolution.Internal.DixonAndersonBoundaryKernel
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Tactic

/-! Kernels obtained from continuous probability families on the ordered cube. -/

@[expose] public section
open Set MeasureTheory ProbabilityTheory
open scoped Topology BoundedContinuousFunction
namespace LaguerreGeneral.Internal

/-- A continuous probability family, regarded as a kernel on its actual subtype. -/
noncomputable def orderedCubeProbabilityKernel {m n : ℕ}
    (F : orderedUnitCube m → ProbabilityMeasure (orderedUnitCube n))
    (hF : Continuous F) : Kernel (orderedUnitCube m) (orderedUnitCube n) where
  toFun x := (F x : Measure (orderedUnitCube n))
  measurable' := measurable_measure_of_continuous_probability_family F hF

lemma orderedCubeProbabilityKernel_apply {m n : ℕ}
    (F : orderedUnitCube m → ProbabilityMeasure (orderedUnitCube n))
    (hF : Continuous F) (x : orderedUnitCube m) :
    orderedCubeProbabilityKernel F hF x = (F x : Measure (orderedUnitCube n)) := rfl

instance orderedCubeProbabilityKernel_isMarkov {m n : ℕ}
    (F : orderedUnitCube m → ProbabilityMeasure (orderedUnitCube n))
    (hF : Continuous F) : IsMarkovKernel (orderedCubeProbabilityKernel F hF) where
  isProbabilityMeasure x := by
    change IsProbabilityMeasure (F x : Measure (orderedUnitCube n))
    infer_instance

lemma orderedCubeProbabilityKernel_integral {m n : ℕ}
    (F : orderedUnitCube m → ProbabilityMeasure (orderedUnitCube n))
    (hF : Continuous F) (x : orderedUnitCube m) (f : orderedUnitCube n → ℝ) :
    (∫ y, f y ∂orderedCubeProbabilityKernel F hF x) =
      ∫ y, f y ∂(F x : Measure (orderedUnitCube n)) := rfl

lemma continuous_orderedCubeProbabilityKernel_integral {m n : ℕ}
    (F : orderedUnitCube m → ProbabilityMeasure (orderedUnitCube n))
    (hF : Continuous F) (f : orderedUnitCube n →ᵇ ℝ) :
    Continuous (fun x => ∫ y, f y ∂orderedCubeProbabilityKernel F hF x) :=
  (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp hF

lemma continuous_orderedCubeProbabilityFamily_integral {A : Type*} [TopologicalSpace A]
    {n : ℕ} (F : A → ProbabilityMeasure (orderedUnitCube n))
    (hF : Continuous F) (f : orderedUnitCube n →ᵇ ℝ) :
    Continuous (fun x => ∫ y, f y ∂(F x : Measure (orderedUnitCube n))) :=
  (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp hF

lemma integrable_orderedPolynomialEval (n : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (μ : Measure (orderedUnitCube n)) [IsFiniteMeasure μ] :
    Integrable (fun y => MvPolynomial.eval y.val p) μ := by
  obtain ⟨C, hC⟩ := polynomial_bound_on_unitCube n p
  exact (integrable_const C).mono'
    (p.continuous_eval.comp continuous_subtype_val).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => hC y.val y.property.2)

end LaguerreGeneral.Internal
