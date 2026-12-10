module

public import LaguerreEvolution.Internal.DixonAndersonNonnegativeContinuity
public import LaguerreEvolution.Internal.LaguerreTraceAlgebra
import Mathlib.Tactic

/-! Exact polynomial link moments at every weak nonnegative upper state.
Continuous, potentially unbounded tests remain integrable and continuous in
the upper state because the actual interlacing fibers are locally compactly
controlled. Exponential trace bounds follow directly from this support. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory MvPolynomial
open scoped BigOperators Topology BoundedContinuousFunction

namespace LaguerreGeneral.Internal

noncomputable def continuousNonnegativeCubeTest (m n : ℕ)
    (f : orderedNonnegativeChamber n → ℝ) (hf : Continuous f) (x : orderedNonnegativeChamber m) :
    orderedUnitCube n →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun y => f (orderedNonnegativeScaleCube m n x y),
    hf.comp (by
      simpa only [Function.comp_def, id_eq] using
        (continuous_orderedNonnegativeScaleCube m n).comp (continuous_const.prodMk continuous_id))⟩

lemma continuousNonnegativeCubeTest_apply (m n : ℕ)
    (f : orderedNonnegativeChamber n → ℝ) (hf : Continuous f)
    (x : orderedNonnegativeChamber m) (y : orderedUnitCube n) :
    continuousNonnegativeCubeTest m n f hf x y = f (orderedNonnegativeScaleCube m n x y) := rfl

lemma continuous_continuousNonnegativeCubeTest (m n : ℕ)
    (f : orderedNonnegativeChamber n → ℝ) (hf : Continuous f) :
    Continuous (continuousNonnegativeCubeTest m n f hf) := by
  let C : orderedNonnegativeChamber m → C(orderedUnitCube n, ℝ) :=
    fun x => (continuousNonnegativeCubeTest m n f hf x).toContinuousMap
  have hC : Continuous C := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact hf.comp (continuous_orderedNonnegativeScaleCube m n)
  exact (ContinuousMap.isometryEquivBoundedOfCompact (orderedUnitCube n) ℝ).continuous.comp hC

lemma dixonAndersonNonnegativeOrderedKernel_integrable_continuous (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (f : orderedNonnegativeChamber n → ℝ) (hf : Continuous f)
    (x : orderedNonnegativeChamber (n+1)) :
    Integrable f (dixonAndersonNonnegativeOrderedKernel n θ hθ x) := by
  have hcube : Continuous (orderedNonnegativeScaleCube (n+1) n x) := by
    simpa only [Function.comp_def, id_eq] using
      (continuous_orderedNonnegativeScaleCube (n+1) n).comp (continuous_const.prodMk continuous_id)
  rw [dixonAndersonNonnegativeOrderedKernel_apply]
  exact (integrable_map_measure hf.aestronglyMeasurable hcube.measurable.aemeasurable).mpr
    ((continuousNonnegativeCubeTest (n+1) n f hf x).integrable _)

lemma dixonAndersonNonnegativeKernel_integrable_continuous (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (f : (Fin n → ℝ) → ℝ) (hf : Continuous f) (x : orderedNonnegativeChamber (n+1)) :
    Integrable f (dixonAndersonNonnegativeKernel n θ hθ x) := by
  rw [dixonAndersonNonnegativeKernel, Kernel.map_apply _ measurable_subtype_coe]
  exact (integrable_map_measure hf.aestronglyMeasurable measurable_subtype_coe.aemeasurable).mpr
    (dixonAndersonNonnegativeOrderedKernel_integrable_continuous n θ hθ
      (fun y => f y.val) (hf.comp continuous_subtype_val) x)

lemma continuous_dixonAndersonNonnegativeOrderedKernel_integral_of_continuous
    (n : ℕ) (θ : ℝ) (hθ : 0 < θ) (f : orderedNonnegativeChamber n → ℝ) (hf : Continuous f) :
    Continuous (fun x => ∫ y, f y ∂dixonAndersonNonnegativeOrderedKernel n θ hθ x) := by
  have hfamily : Continuous (fun x : orderedNonnegativeChamber (n+1) =>
      dixonAndersonBoundaryFamily n θ hθ (orderedNonnegativeNormalize (n+1) x)) :=
    (continuous_dixonAndersonBoundaryFamily n θ hθ).comp (continuous_orderedNonnegativeNormalize (n+1))
  have h := (continuous_ordered_probability_integral_pair n).comp
    ((continuous_continuousNonnegativeCubeTest (n+1) n f hf).prodMk hfamily)
  have he (x : orderedNonnegativeChamber (n+1)) :
      (∫ y, f y ∂dixonAndersonNonnegativeOrderedKernel n θ hθ x) =
      ∫ y, continuousNonnegativeCubeTest (n+1) n f hf x y
        ∂(dixonAndersonBoundaryFamily n θ hθ (orderedNonnegativeNormalize (n+1) x) : Measure (orderedUnitCube n)) := by
    have hcube : Continuous (orderedNonnegativeScaleCube (n+1) n x) := by
      simpa only [Function.comp_def, id_eq] using
        (continuous_orderedNonnegativeScaleCube (n+1) n).comp (continuous_const.prodMk continuous_id)
    rw [dixonAndersonNonnegativeOrderedKernel_apply,
      integral_map hcube.measurable.aemeasurable hf.aestronglyMeasurable]
    rfl
  simpa only [he, Function.comp_def] using h

lemma continuous_dixonAndersonNonnegativeKernel_integral_of_continuous
    (n : ℕ) (θ : ℝ) (hθ : 0 < θ) (f : (Fin n → ℝ) → ℝ) (hf : Continuous f) :
    Continuous (fun x => ∫ y, f y ∂dixonAndersonNonnegativeKernel n θ hθ x) := by
  have h := continuous_dixonAndersonNonnegativeOrderedKernel_integral_of_continuous n θ hθ
    (fun y => f y.val) (hf.comp continuous_subtype_val)
  simpa only [dixonAndersonNonnegativeKernel, Kernel.map_apply _ measurable_subtype_coe,
    integral_map measurable_subtype_coe.aemeasurable hf.aestronglyMeasurable] using h

lemma dixonAndersonNonnegativeKernel_polynomial_integral (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : orderedNonnegativeChamber (n+1)) (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) :
    Integrable (fun y => MvPolynomial.eval y p) (dixonAndersonNonnegativeKernel n θ hθ x) ∧
      (∫ y, MvPolynomial.eval y p ∂dixonAndersonNonnegativeKernel n θ hθ x) =
        MvPolynomial.eval x.val (linkPolynomialRepresentative n θ hθ p hp) := by
  refine ⟨dixonAndersonNonnegativeKernel_polynomial_integrable n θ hθ x p, ?_⟩
  have he : (fun z : orderedNonnegativeChamber (n+1) =>
      ∫ y, MvPolynomial.eval y p ∂dixonAndersonNonnegativeKernel n θ hθ z) =
      (fun z => MvPolynomial.eval z.val (linkPolynomialRepresentative n θ hθ p hp)) := by
    apply orderedNonnegative_continuous_eq_of_eq_strict (n+1) _ _
      (continuous_dixonAndersonNonnegativeKernel_integral_of_continuous n θ hθ _ p.continuous_eval)
      ((linkPolynomialRepresentative n θ hθ p hp).continuous_eval.comp continuous_subtype_val)
    intro z hz
    rw [dixonAndersonNonnegativeKernel_strict n θ hθ z hz]
    exact (linkPolynomialRepresentative_spec n θ hθ p hp).2.2 z.val hz
  exact congrFun he x

lemma dixonAndersonNonnegativeOrderedKernel_polynomial_integral (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : orderedNonnegativeChamber (n+1)) (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) :
    Integrable (fun y => MvPolynomial.eval y.val p) (dixonAndersonNonnegativeOrderedKernel n θ hθ x) ∧
      (∫ y, MvPolynomial.eval y.val p ∂dixonAndersonNonnegativeOrderedKernel n θ hθ x) =
        MvPolynomial.eval x.val (linkPolynomialRepresentative n θ hθ p hp) := by
  refine ⟨dixonAndersonNonnegativeOrderedKernel_integrable_continuous n θ hθ _
    (p.continuous_eval.comp continuous_subtype_val) x, ?_⟩
  have h := (dixonAndersonNonnegativeKernel_polynomial_integral n θ hθ x p hp).2
  rw [dixonAndersonNonnegativeKernel, Kernel.map_apply _ measurable_subtype_coe,
    integral_map measurable_subtype_coe.aemeasurable p.continuous_eval.aestronglyMeasurable] at h
  exact h

lemma dixonAndersonNonnegativeOrderedKernel_moment (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : orderedNonnegativeChamber (n+1)) (k : ℕ) (p : symmetricDegreeSubmodule n k) :
    (∫ y, MvPolynomial.eval y.val p.val ∂dixonAndersonNonnegativeOrderedKernel n θ hθ x) =
      MvPolynomial.eval x.val (linkDegreeLinearMap n k θ hθ p).val :=
  (dixonAndersonNonnegativeOrderedKernel_polynomial_integral n θ hθ x p.val
    ((mem_symmetricDegreeSubmodule n k p.val).mp p.property).1).2

lemma dixonAndersonNonnegativeKernel_moment (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : orderedNonnegativeChamber (n+1)) (k : ℕ) (p : symmetricDegreeSubmodule n k) :
    (∫ y, MvPolynomial.eval y p.val ∂dixonAndersonNonnegativeKernel n θ hθ x) =
      MvPolynomial.eval x.val (linkDegreeLinearMap n k θ hθ p).val :=
  (dixonAndersonNonnegativeKernel_polynomial_integral n θ hθ x p.val
    ((mem_symmetricDegreeSubmodule n k p.val).mp p.property).1).2

lemma interlacing_laguerreTrace_le (n : ℕ) (x : Fin (n+1) → ℝ) (y : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : y ∈ interlacingRegion n x) :
    laguerreTrace n y ≤ laguerreTrace (n+1) x := by
  have hs : (∑ i, y i) ≤ ∑ i : Fin n, x i.succ := Finset.sum_le_sum fun i _ => (hy i).2
  unfold laguerreTrace
  rw [Fin.sum_univ_succ]
  exact hs.trans (le_add_of_nonneg_left (hx 0))

lemma dixonAndersonNonnegativeKernel_exp_trace_bound (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : orderedNonnegativeChamber (n+1)) (ε : ℝ) (hε : 0 ≤ ε) :
    Integrable (fun y => Real.exp (ε * laguerreTrace n y)) (dixonAndersonNonnegativeKernel n θ hθ x) ∧
      (∫ y, Real.exp (ε * laguerreTrace n y) ∂dixonAndersonNonnegativeKernel n θ hθ x) ≤
        Real.exp (ε * laguerreTrace (n+1) x.val) := by
  have hf : Continuous (fun y : Fin n → ℝ => Real.exp (ε * laguerreTrace n y)) := by
    apply Real.continuous_exp.comp
    exact continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_apply i)
  have hi := dixonAndersonNonnegativeKernel_integrable_continuous n θ hθ _ hf x
  refine ⟨hi, ?_⟩
  have hb : ∀ᵐ y ∂dixonAndersonNonnegativeKernel n θ hθ x,
      Real.exp (ε * laguerreTrace n y) ≤ Real.exp (ε * laguerreTrace (n+1) x.val) :=
    (dixonAndersonNonnegativeKernel_ae_interlacing n θ hθ x).mono fun y hy =>
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (interlacing_laguerreTrace_le n x.val y x.property.2 hy) hε)
  have hh := integral_mono_ae hi (integrable_const (Real.exp (ε * laguerreTrace (n+1) x.val))) hb
  simpa only [integral_const, probReal_univ, one_smul] using hh

lemma dixonAndersonNonnegativeOrderedKernel_exp_trace_bound (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : orderedNonnegativeChamber (n+1)) (ε : ℝ) (hε : 0 ≤ ε) :
    Integrable (fun y => Real.exp (ε * laguerreTrace n y.val)) (dixonAndersonNonnegativeOrderedKernel n θ hθ x) ∧
      (∫ y, Real.exp (ε * laguerreTrace n y.val) ∂dixonAndersonNonnegativeOrderedKernel n θ hθ x) ≤
        Real.exp (ε * laguerreTrace (n+1) x.val) := by
  have h := dixonAndersonNonnegativeKernel_exp_trace_bound n θ hθ x ε hε
  have hf : Continuous (fun y : Fin n → ℝ => Real.exp (ε * laguerreTrace n y)) := by
    apply Real.continuous_exp.comp
    exact continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_apply i)
  rw [dixonAndersonNonnegativeKernel, Kernel.map_apply _ measurable_subtype_coe,
    integrable_map_measure hf.aestronglyMeasurable measurable_subtype_coe.aemeasurable,
    integral_map measurable_subtype_coe.aemeasurable hf.aestronglyMeasurable] at h
  exact h

end LaguerreGeneral.Internal
