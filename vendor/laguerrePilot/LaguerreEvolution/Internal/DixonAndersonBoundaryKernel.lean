module

public import LaguerreEvolution.Internal.DixonAndersonBoundaryLimits
import Mathlib.Tactic

/-! The boundary family selected from the unique continuous extension,
with full characterization and the resulting measurable Markov link kernel. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory MvPolynomial
open scoped Topology BigOperators BoundedContinuousFunction

namespace LaguerreGeneral.Internal

/-- The unique continuous extension, chosen only from the proved ∃! theorem. -/
noncomputable def dixonAndersonBoundaryFamily (n : ℕ) (θ : ℝ) (hθ : 0 < θ) :
    C(orderedUnitCube (n + 1), ProbabilityMeasure (orderedUnitCube n)) :=
  Classical.choose (exists_unique_continuous_dixonAnderson_cube_extension_with_moments n θ hθ).exists

lemma dixonAndersonBoundaryFamily_spec (n : ℕ) (θ : ℝ) (hθ : 0 < θ) :
    (∀ z : strictOrderedUnitCube (n + 1),
      dixonAndersonBoundaryFamily n θ hθ (strictOrderedCubeInclusion (n + 1) z) =
        dixonAndersonOrderedCubeLaw n θ hθ z) ∧
    (∀ x : orderedUnitCube (n + 1),
      orderedProbabilityMomentMap n (dixonAndersonBoundaryFamily n θ hθ x) =
        orderedCubeLinkMomentMap n θ hθ x) ∧
    (∀ G : C(orderedUnitCube (n + 1), ProbabilityMeasure (orderedUnitCube n)),
      (∀ z : strictOrderedUnitCube (n + 1),
        G (strictOrderedCubeInclusion (n + 1) z) = dixonAndersonOrderedCubeLaw n θ hθ z) →
      G = dixonAndersonBoundaryFamily n θ hθ) := by
  have hs := Classical.choose_spec
    (exists_unique_continuous_dixonAnderson_cube_extension_with_moments n θ hθ).exists
  refine ⟨hs.1, hs.2, ?_⟩
  intro G hG
  exact (exists_unique_continuous_dixonAnderson_cube_extension n θ hθ).unique hG hs.1

lemma continuous_dixonAndersonBoundaryFamily (n : ℕ) (θ : ℝ) (hθ : 0 < θ) :
    Continuous (dixonAndersonBoundaryFamily n θ hθ) :=
  (dixonAndersonBoundaryFamily n θ hθ).continuous

lemma measurable_measure_of_continuous_probability_family
    {A E : Type*} [MeasurableSpace A] [TopologicalSpace A] [BorelSpace A]
    [MeasurableSpace E] [PseudoEMetricSpace E] [BorelSpace E]
    (F : A → ProbabilityMeasure E) (hF : Continuous F) :
    Measurable (fun a => (F a : Measure E)) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (by rw [BorelSpace.measurable_eq (α := E), borel_eq_generateFrom_isClosed]) isPiSystem_isClosed
  intro s hs
  exact ENNReal.measurable_of_tendsto
    (fun k => ((ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction (hs.apprSeq k)).comp hF).measurable)
    (tendsto_pi_nhds.mpr fun a => HasOuterApproxClosed.tendsto_lintegral_apprSeq hs (F a : Measure E))

/-- The continuous boundary law mapped to the actual ambient lower tuple space. -/
noncomputable def dixonAndersonBoundaryKernel (n : ℕ) (θ : ℝ) (hθ : 0 < θ) :
    Kernel (orderedUnitCube (n + 1)) (Fin n → ℝ) where
  toFun x := (dixonAndersonBoundaryFamily n θ hθ x : Measure (orderedUnitCube n)).map Subtype.val
  measurable' := (Measure.measurable_map _ measurable_subtype_coe).comp
    (measurable_measure_of_continuous_probability_family _ (continuous_dixonAndersonBoundaryFamily n θ hθ))

lemma dixonAndersonBoundaryKernel_apply (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : orderedUnitCube (n + 1)) :
    dixonAndersonBoundaryKernel n θ hθ x =
      (dixonAndersonBoundaryFamily n θ hθ x : Measure (orderedUnitCube n)).map Subtype.val := rfl

instance dixonAndersonBoundaryKernel_isMarkov (n : ℕ) (θ : ℝ) (hθ : 0 < θ) :
    IsMarkovKernel (dixonAndersonBoundaryKernel n θ hθ) where
  isProbabilityMeasure x := by
    change IsProbabilityMeasure ((dixonAndersonBoundaryFamily n θ hθ x : Measure (orderedUnitCube n)).map Subtype.val)
    infer_instance

lemma dixonAndersonBoundaryKernel_strict (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : strictOrderedUnitCube (n + 1)) :
    dixonAndersonBoundaryKernel n θ hθ (strictOrderedCubeInclusion (n + 1) x) =
      dixonAndersonMeasureExpr n θ x.val := by
  rw [dixonAndersonBoundaryKernel_apply, (dixonAndersonBoundaryFamily_spec n θ hθ).1 x]
  exact dixonAndersonOrderedCubeLaw_map n θ hθ x

lemma dixonAndersonBoundaryKernel_ae_orderedCube (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : orderedUnitCube (n + 1)) :
    ∀ᵐ y ∂dixonAndersonBoundaryKernel n θ hθ x, y ∈ orderedUnitCube n := by
  rw [dixonAndersonBoundaryKernel_apply]
  exact (ae_map_iff measurable_subtype_coe.aemeasurable (isClosed_orderedUnitCube n).measurableSet).mpr
    (Filter.Eventually.of_forall fun y => y.property)

lemma dixonAndersonBoundaryKernel_polynomial_integral (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : orderedUnitCube (n + 1)) (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) :
    Integrable (fun y => MvPolynomial.eval y p) (dixonAndersonBoundaryKernel n θ hθ x) ∧
      (∫ y, MvPolynomial.eval y p ∂dixonAndersonBoundaryKernel n θ hθ x) =
        MvPolynomial.eval x.val (linkPolynomialRepresentative n θ hθ p hp) := by
  refine ⟨integrable_eval_of_ae_unitCube n _
    ((dixonAndersonBoundaryKernel_ae_orderedCube n θ hθ x).mono fun _ h => h.2) p, ?_⟩
  rw [dixonAndersonBoundaryKernel_apply,
    integral_map measurable_subtype_coe.aemeasurable p.continuous_eval.aestronglyMeasurable]
  exact congrFun ((dixonAndersonBoundaryFamily_spec n θ hθ).2.1 x) ⟨p, hp⟩

lemma continuous_dixonAndersonBoundaryKernel_integral (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (f : (Fin n → ℝ) →ᵇ ℝ) :
    Continuous (fun x => ∫ y, f y ∂dixonAndersonBoundaryKernel n θ hθ x) := by
  have hc := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (f.compContinuous ⟨Subtype.val, continuous_subtype_val⟩)).comp
      (continuous_dixonAndersonBoundaryFamily n θ hθ)
  simpa only [dixonAndersonBoundaryKernel_apply,
    integral_map measurable_subtype_coe.aemeasurable f.continuous.aestronglyMeasurable,
    BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk, Function.comp_def] using hc

end LaguerreGeneral.Internal
