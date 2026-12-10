module

public import LaguerreEvolution.Internal.OrderedPolynomialSeparation
public import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic

/-! Finite measures on the closed ordered cube are determined by symmetric
polynomial moments. No stochastic law or link kernel is postulated here. -/

@[expose] public section

open Set MeasureTheory MvPolynomial BoundedContinuousFunction

namespace LaguerreGeneral.Internal

/-- Literal bounded continuous evaluation on the compact ordered cube. -/
noncomputable def orderedPolynomialEval (n : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    orderedUnitCube n →ᵇ ℝ :=
  mkOfCompact ⟨fun x => MvPolynomial.eval x.val p,
    p.continuous_eval.comp continuous_subtype_val⟩

/-- The algebra of actual symmetric polynomial evaluations, with real star. -/
noncomputable def orderedSymmetricPolynomialAlgebra (n : ℕ) :
    StarSubalgebra ℝ (orderedUnitCube n →ᵇ ℝ) where
  carrier := {f | ∃ p : MvPolynomial (Fin n) ℝ,
    p.IsSymmetric ∧ orderedPolynomialEval n p = f}
  zero_mem' := ⟨0, IsSymmetric.zero, by ext; simp [orderedPolynomialEval]⟩
  one_mem' := ⟨1, IsSymmetric.one, by ext; simp [orderedPolynomialEval]⟩
  add_mem' := by
    rintro f g ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    exact ⟨p + q, hp.add hq, by ext; simp [orderedPolynomialEval]⟩
  mul_mem' := by
    rintro f g ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    exact ⟨p * q, hp.mul hq, by ext; simp [orderedPolynomialEval]⟩
  algebraMap_mem' c := ⟨MvPolynomial.C c, IsSymmetric.C c,
    by ext; simp [orderedPolynomialEval]⟩
  star_mem' := by
    intro f hf
    have heq : star f = f := by ext; simp
    simpa only [heq] using hf

lemma orderedSymmetricPolynomialAlgebra_separatesPoints (n : ℕ) :
    ((orderedSymmetricPolynomialAlgebra n).map (toContinuousMapStarₐ ℝ)).SeparatesPoints := by
  intro x y hne
  obtain ⟨p, hp, hxy⟩ := exists_symmetric_polynomial_separating_ordered n x.val y.val
    x.property.1 y.property.1 (fun he => hne (Subtype.ext he))
  refine ⟨_, ⟨(orderedPolynomialEval n p).toContinuousMap, ?_, rfl⟩, hxy⟩
  exact ⟨orderedPolynomialEval n p, ⟨p, hp, rfl⟩, rfl⟩

lemma orderedCube_measure_eq_of_symmetric_moments (n : ℕ)
    (μ ν : Measure (orderedUnitCube n)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ p : MvPolynomial (Fin n) ℝ, p.IsSymmetric →
      (∫ x, MvPolynomial.eval x.val p ∂μ) = ∫ x, MvPolynomial.eval x.val p ∂ν) :
    μ = ν := by
  apply ext_of_forall_mem_subalgebra_integral_eq_of_pseudoEMetric_complete_countable
    (orderedSymmetricPolynomialAlgebra_separatesPoints n)
  rintro g ⟨p, hp, rfl⟩
  exact h p hp

lemma measure_eq_of_ae_orderedCube_symmetric_moments (n : ℕ)
    (μ ν : Measure (Fin n → ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ x ∂μ, x ∈ orderedUnitCube n)
    (hν : ∀ᵐ x ∂ν, x ∈ orderedUnitCube n)
    (h : ∀ p : MvPolynomial (Fin n) ℝ, p.IsSymmetric →
      (∫ x, MvPolynomial.eval x p ∂μ) = ∫ x, MvPolynomial.eval x p ∂ν) :
    μ = ν := by
  have hs := (isClosed_orderedUnitCube n).measurableSet
  have heq := orderedCube_measure_eq_of_symmetric_moments n
    (μ.comap Subtype.val) (ν.comap Subtype.val) (fun p hp => by
      rw [integral_subtype_comap hs (fun x => MvPolynomial.eval x p),
        integral_subtype_comap hs (fun x => MvPolynomial.eval x p),
        Measure.restrict_eq_self_of_ae_mem hμ, Measure.restrict_eq_self_of_ae_mem hν]
      exact h p hp)
  have hmap := congrArg (Measure.map (Subtype.val : orderedUnitCube n → Fin n → ℝ)) heq
  simpa only [map_comap_subtype_coe hs, Measure.restrict_eq_self_of_ae_mem hμ,
    Measure.restrict_eq_self_of_ae_mem hν] using hmap

lemma map_eq_of_ae_orderedCube_symmetric_moments
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : Measure Ω) (Q : Measure Ξ) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (n : ℕ) (X : Ω → Fin n → ℝ) (Y : Ξ → Fin n → ℝ)
    (hX : AEMeasurable X P) (hY : AEMeasurable Y Q)
    (hXcube : ∀ᵐ ω ∂P, X ω ∈ orderedUnitCube n)
    (hYcube : ∀ᵐ ω ∂Q, Y ω ∈ orderedUnitCube n)
    (h : ∀ p : MvPolynomial (Fin n) ℝ, p.IsSymmetric →
      (∫ ω, MvPolynomial.eval (X ω) p ∂P) = ∫ ω, MvPolynomial.eval (Y ω) p ∂Q) :
    P.map X = Q.map Y := by
  apply measure_eq_of_ae_orderedCube_symmetric_moments n (P.map X) (Q.map Y)
  · exact (ae_map_iff hX (isClosed_orderedUnitCube n).measurableSet).mpr hXcube
  · exact (ae_map_iff hY (isClosed_orderedUnitCube n).measurableSet).mpr hYcube
  · intro p hp
    rw [integral_map hX p.continuous_eval.aestronglyMeasurable,
      integral_map hY p.continuous_eval.aestronglyMeasurable]
    exact h p hp

end LaguerreGeneral.Internal
