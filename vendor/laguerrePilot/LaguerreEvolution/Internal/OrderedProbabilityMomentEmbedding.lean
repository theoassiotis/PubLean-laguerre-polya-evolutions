module

public import LaguerreEvolution.Internal.OrderedMomentDeterminacy
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic

/-! Actual symmetric moments embed probability laws on the closed ordered cube
as a compact, closed subspace of a product of real lines. -/

@[expose] public section

open Set MeasureTheory MvPolynomial

namespace LaguerreGeneral.Internal

/-- The literal family of symmetric-polynomial integrals of a probability law. -/
noncomputable def orderedProbabilityMomentMap (n : ℕ)
    (μ : ProbabilityMeasure (orderedUnitCube n)) : symmetricSubalgebra (Fin n) ℝ → ℝ :=
  fun p => ∫ x, MvPolynomial.eval x.val p.val ∂(μ : Measure (orderedUnitCube n))

lemma continuous_orderedProbabilityMomentMap (n : ℕ) :
    Continuous (orderedProbabilityMomentMap n) := by
  apply continuous_pi
  intro p
  exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (orderedPolynomialEval n p.val)

lemma orderedProbabilityMomentMap_injective (n : ℕ) :
    Function.Injective (orderedProbabilityMomentMap n) := by
  intro μ ν h
  apply ProbabilityMeasure.toMeasure_injective
  apply orderedCube_measure_eq_of_symmetric_moments n (μ : Measure _) (ν : Measure _)
  intro p hp
  exact congrFun h ⟨p, hp⟩

lemma orderedProbabilityMomentMap_isClosedEmbedding (n : ℕ) :
    Topology.IsClosedEmbedding (orderedProbabilityMomentMap n) :=
  (continuous_orderedProbabilityMomentMap n).isClosedEmbedding
    (orderedProbabilityMomentMap_injective n)

lemma isClosed_range_orderedProbabilityMomentMap (n : ℕ) :
    IsClosed (Set.range (orderedProbabilityMomentMap n)) :=
  (orderedProbabilityMomentMap_isClosedEmbedding n).isClosed_range

end LaguerreGeneral.Internal
