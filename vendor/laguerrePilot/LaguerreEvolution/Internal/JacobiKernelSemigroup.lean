module

public import LaguerreEvolution.Internal.OrderedCubeProbabilityKernel
public import LaguerreEvolution.Internal.DegreeFlowSemigroup
import Mathlib.Tactic

/-! Kernel semigroup consequences of actual finite-degree moment identities.
The probability family and its proved moments are explicit inputs. -/

@[expose] public section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal Topology
namespace LaguerreGeneral.Internal

lemma polynomial_moment_kernel_zero (n : ℕ)
    (A : ∀ k, Module.End ℝ (symmetricDegreeSubmodule n k))
    (F : ℝ≥0 → orderedUnitCube n → ProbabilityMeasure (orderedUnitCube n))
    (hF : ∀ T, Continuous (F T))
    (hm : ∀ T x k (p : symmetricDegreeSubmodule n k),
      (∫ y, MvPolynomial.eval y.val p.val ∂(F T x : Measure (orderedUnitCube n))) =
        MvPolynomial.eval x.val (degreeLinearFlow n k (A k) p (T : ℝ)).val) :
    orderedCubeProbabilityKernel (F 0) (hF 0) = Kernel.id := by
  apply Kernel.ext
  intro x
  change (F 0 x : Measure (orderedUnitCube n)) = Measure.dirac x
  apply orderedCube_measure_eq_of_symmetric_moments n
  intro p hp
  let q : symmetricDegreeSubmodule n p.totalDegree :=
    ⟨p, (mem_symmetricDegreeSubmodule n p.totalDegree p).mpr ⟨hp, le_rfl⟩⟩
  have h := hm 0 x p.totalDegree q
  simpa only [NNReal.coe_zero, degreeLinearFlow_zero, integral_dirac] using h

lemma polynomial_moment_kernel_semigroup (n : ℕ)
    (A : ∀ k, Module.End ℝ (symmetricDegreeSubmodule n k))
    (F : ℝ≥0 → orderedUnitCube n → ProbabilityMeasure (orderedUnitCube n))
    (hF : ∀ T, Continuous (F T))
    (hm : ∀ T x k (p : symmetricDegreeSubmodule n k),
      (∫ y, MvPolynomial.eval y.val p.val ∂(F T x : Measure (orderedUnitCube n))) =
        MvPolynomial.eval x.val (degreeLinearFlow n k (A k) p (T : ℝ)).val)
    (s t : ℝ≥0) :
    orderedCubeProbabilityKernel (F (s + t)) (hF (s + t)) =
      orderedCubeProbabilityKernel (F t) (hF t) ∘ₖ
        orderedCubeProbabilityKernel (F s) (hF s) := by
  apply Kernel.ext
  intro x
  apply orderedCube_measure_eq_of_symmetric_moments n
  intro p hp
  let q : symmetricDegreeSubmodule n p.totalDegree :=
    ⟨p, (mem_symmetricDegreeSubmodule n p.totalDegree p).mpr ⟨hp, le_rfl⟩⟩
  rw [Kernel.integral_comp (integrable_orderedPolynomialEval n p _)]
  change (∫ y, MvPolynomial.eval y.val q.val
    ∂(F (s + t) x : Measure (orderedUnitCube n))) =
    ∫ y, (∫ z, MvPolynomial.eval z.val q.val
      ∂(F t y : Measure (orderedUnitCube n)))
      ∂(F s x : Measure (orderedUnitCube n))
  simp_rw [hm]
  rw [NNReal.coe_add, degreeLinearFlow_add]

lemma jacobi_polynomial_moment_kernel_zero (n : ℕ) (a b θ : ℝ)
    (F : ℝ≥0 → orderedUnitCube n → ProbabilityMeasure (orderedUnitCube n))
    (hF : ∀ T, Continuous (F T))
    (hm : ∀ T x k (p : symmetricDegreeSubmodule n k),
      (∫ y, MvPolynomial.eval y.val p.val ∂(F T x : Measure (orderedUnitCube n))) =
        MvPolynomial.eval x.val
          (degreeLinearFlow n k (jacobiDegreeLinearMap n k a b θ) p (T : ℝ)).val) :
    orderedCubeProbabilityKernel (F 0) (hF 0) = Kernel.id :=
  polynomial_moment_kernel_zero n (fun k => jacobiDegreeLinearMap n k a b θ) F hF hm

lemma jacobi_polynomial_moment_kernel_semigroup (n : ℕ) (a b θ : ℝ)
    (F : ℝ≥0 → orderedUnitCube n → ProbabilityMeasure (orderedUnitCube n))
    (hF : ∀ T, Continuous (F T))
    (hm : ∀ T x k (p : symmetricDegreeSubmodule n k),
      (∫ y, MvPolynomial.eval y.val p.val ∂(F T x : Measure (orderedUnitCube n))) =
        MvPolynomial.eval x.val
          (degreeLinearFlow n k (jacobiDegreeLinearMap n k a b θ) p (T : ℝ)).val)
    (s t : ℝ≥0) :
    orderedCubeProbabilityKernel (F (s + t)) (hF (s + t)) =
      orderedCubeProbabilityKernel (F t) (hF t) ∘ₖ
        orderedCubeProbabilityKernel (F s) (hF s) :=
  polynomial_moment_kernel_semigroup n (fun k => jacobiDegreeLinearMap n k a b θ)
    F hF hm s t

end LaguerreGeneral.Internal
