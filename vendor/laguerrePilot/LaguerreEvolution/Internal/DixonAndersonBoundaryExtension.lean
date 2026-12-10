module

public import LaguerreEvolution.Internal.StrictCubeApproximation
public import LaguerreEvolution.Internal.OrderedProbabilityMomentEmbedding
public import LaguerreEvolution.Internal.DixonAndersonMixture
import Mathlib.Tactic

/-! Existence and uniqueness of a continuous probability-law extension of the
ACTUAL strict Dixon–Anderson laws. No boundary kernel is selected here. -/

@[expose] public section

open Set MeasureTheory MvPolynomial
open scoped Topology

namespace LaguerreGeneral.Internal

/-- The actual strict source law on its proved closed ordered lower support. -/
noncomputable def dixonAndersonOrderedCubeLaw (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : strictOrderedUnitCube (n + 1)) : ProbabilityMeasure (orderedUnitCube n) :=
  ⟨(dixonAndersonMeasureExpr n θ x.val).comap Subtype.val, by
    let := dixonAnderson_probability_of_pos n θ hθ x.val x.property.1
    apply (MeasurableEmbedding.subtype_coe (isClosed_orderedUnitCube n).measurableSet).isProbabilityMeasure_comap
    simpa only [Subtype.range_coe, dixonAndersonCubeKernel_apply] using
      dixonAndersonCubeKernel_ae_orderedCube n θ x⟩

lemma dixonAndersonOrderedCubeLaw_map (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : strictOrderedUnitCube (n + 1)) :
    (dixonAndersonOrderedCubeLaw n θ hθ x : Measure (orderedUnitCube n)).map Subtype.val =
      dixonAndersonMeasureExpr n θ x.val := by
  change ((dixonAndersonMeasureExpr n θ x.val).comap Subtype.val).map Subtype.val = _
  have hs : ∀ᵐ y ∂dixonAndersonMeasureExpr n θ x.val, y ∈ orderedUnitCube n := by
    simpa only [dixonAndersonCubeKernel_apply] using dixonAndersonCubeKernel_ae_orderedCube n θ x
  rw [map_comap_subtype_coe (isClosed_orderedUnitCube n).measurableSet,
    Measure.restrict_eq_self_of_ae_mem hs]

set_option backward.isDefEq.respectTransparency false in
lemma dixonAndersonOrderedCubeLaw_moment (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : strictOrderedUnitCube (n + 1)) (p : symmetricSubalgebra (Fin n) ℝ) :
    orderedProbabilityMomentMap n (dixonAndersonOrderedCubeLaw n θ hθ x) p =
      MvPolynomial.eval x.val (linkPolynomialRepresentative n θ hθ p.val p.property) := by
  change (∫ y : orderedUnitCube n, MvPolynomial.eval y.val p.val
    ∂(dixonAndersonMeasureExpr n θ x.val).comap Subtype.val) = _
  have hs : ∀ᵐ y ∂dixonAndersonMeasureExpr n θ x.val, y ∈ orderedUnitCube n := by
    simpa only [dixonAndersonCubeKernel_apply] using dixonAndersonCubeKernel_ae_orderedCube n θ x
  rw [integral_subtype_comap (isClosed_orderedUnitCube n).measurableSet
      (fun y => MvPolynomial.eval y p.val),
    Measure.restrict_eq_self_of_ae_mem hs]
  exact (linkPolynomialRepresentative_spec n θ hθ p.val p.property).2.2 x.val x.property.1

/-- Literal evaluation of the already characterized source polynomial link. -/
noncomputable def orderedCubeLinkMomentMap (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : orderedUnitCube (n + 1)) : symmetricSubalgebra (Fin n) ℝ → ℝ :=
  fun p => MvPolynomial.eval x.val (linkPolynomialRepresentative n θ hθ p.val p.property)

lemma continuous_orderedCubeLinkMomentMap (n : ℕ) (θ : ℝ) (hθ : 0 < θ) :
    Continuous (orderedCubeLinkMomentMap n θ hθ) := by
  apply continuous_pi
  intro p
  exact (linkPolynomialRepresentative n θ hθ p.val p.property).continuous_eval.comp
    continuous_subtype_val

lemma dixonAndersonOrderedCubeLaw_momentMap (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : strictOrderedUnitCube (n + 1)) :
    orderedProbabilityMomentMap n (dixonAndersonOrderedCubeLaw n θ hθ x) =
      orderedCubeLinkMomentMap n θ hθ (strictOrderedCubeInclusion (n + 1) x) := by
  funext p
  exact dixonAndersonOrderedCubeLaw_moment n θ hθ x p

lemma orderedCubeLinkMomentMap_mem_range (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : orderedUnitCube (n + 1)) :
    orderedCubeLinkMomentMap n θ hθ x ∈ Set.range (orderedProbabilityMomentMap n) := by
  exact (denseRange_strictOrderedCubeInclusion (n + 1)).induction_on
    (p := fun z => orderedCubeLinkMomentMap n θ hθ z ∈ Set.range (orderedProbabilityMomentMap n)) x
    ((isClosed_range_orderedProbabilityMomentMap n).preimage
      (continuous_orderedCubeLinkMomentMap n θ hθ))
    (fun z => ⟨dixonAndersonOrderedCubeLaw n θ hθ z,
      dixonAndersonOrderedCubeLaw_momentMap n θ hθ z⟩)

set_option backward.isDefEq.respectTransparency false in
lemma exists_unique_continuous_dixonAnderson_cube_extension (n : ℕ) (θ : ℝ) (hθ : 0 < θ) :
    ∃! F : C(orderedUnitCube (n + 1), ProbabilityMeasure (orderedUnitCube n)),
      ∀ x : strictOrderedUnitCube (n + 1),
        F (strictOrderedCubeInclusion (n + 1) x) = dixonAndersonOrderedCubeLaw n θ hθ x := by
  let e := (orderedProbabilityMomentMap_isClosedEmbedding n).isEmbedding.toHomeomorph
  let F : C(orderedUnitCube (n + 1), ProbabilityMeasure (orderedUnitCube n)) :=
    ⟨fun x => e.symm ⟨orderedCubeLinkMomentMap n θ hθ x,
        orderedCubeLinkMomentMap_mem_range n θ hθ x⟩,
      e.symm.continuous.comp ((continuous_orderedCubeLinkMomentMap n θ hθ).subtype_mk _)⟩
  have hF (x : orderedUnitCube (n + 1)) :
      orderedProbabilityMomentMap n (F x) = orderedCubeLinkMomentMap n θ hθ x :=
    congrArg Subtype.val (e.apply_symm_apply
      ⟨orderedCubeLinkMomentMap n θ hθ x, orderedCubeLinkMomentMap_mem_range n θ hθ x⟩)
  have hs (x : strictOrderedUnitCube (n + 1)) :
      F (strictOrderedCubeInclusion (n + 1) x) = dixonAndersonOrderedCubeLaw n θ hθ x := by
    apply orderedProbabilityMomentMap_injective n
    rw [hF, dixonAndersonOrderedCubeLaw_momentMap]
  refine ⟨F, hs, ?_⟩
  intro G hG
  apply DFunLike.coe_injective
  apply (denseRange_strictOrderedCubeInclusion (n + 1)).equalizer G.continuous F.continuous
  funext x
  exact (hG x).trans (hs x).symm

end LaguerreGeneral.Internal
