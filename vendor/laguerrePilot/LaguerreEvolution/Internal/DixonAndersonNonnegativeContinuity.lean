module

public import LaguerreEvolution.Internal.DixonAndersonNonnegativeKernel
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
import Mathlib.Tactic

/-! Weak continuity and uniqueness of the actual unbounded nonnegative
Dixon–Anderson extension. Compact pullbacks vary in the uniform norm; no
uniform continuity assumption on the ambient test function is imposed. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology BoundedContinuousFunction

namespace LaguerreGeneral.Internal

lemma continuous_ordered_probability_integral_pair (n : ℕ) :
    Continuous (fun p : (orderedUnitCube n →ᵇ ℝ) × ProbabilityMeasure (orderedUnitCube n) =>
      ∫ y, p.1 y ∂(p.2 : Measure (orderedUnitCube n))) := by
  apply continuous_prod_of_continuous_lipschitzWith _ 1
  · exact fun f => ProbabilityMeasure.continuous_integral_boundedContinuousFunction f
  · intro μ
    apply LipschitzWith.of_dist_le_mul
    intro f g
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    have he : (∫ y, f y ∂(μ : Measure (orderedUnitCube n))) - ∫ y, g y ∂(μ : Measure (orderedUnitCube n)) =
        ∫ y, (f - g) y ∂(μ : Measure (orderedUnitCube n)) :=
      (integral_sub (f.integrable _) (g.integrable _)).symm
    rw [he]
    exact (f-g).norm_integral_le_norm _

noncomputable def nonnegativeScaledCubeTest (m n : ℕ)
    (f : orderedNonnegativeChamber n →ᵇ ℝ) (x : orderedNonnegativeChamber m) :
    orderedUnitCube n →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun y => f (orderedNonnegativeScaleCube m n x y),
    f.continuous.comp (by
      simpa only [Function.comp_def, id_eq] using
        (continuous_orderedNonnegativeScaleCube m n).comp (continuous_const.prodMk continuous_id))⟩

lemma nonnegativeScaledCubeTest_apply (m n : ℕ) (f : orderedNonnegativeChamber n →ᵇ ℝ)
    (x : orderedNonnegativeChamber m) (y : orderedUnitCube n) :
    nonnegativeScaledCubeTest m n f x y = f (orderedNonnegativeScaleCube m n x y) := rfl

lemma continuous_nonnegativeScaledCubeTest (m n : ℕ) (f : orderedNonnegativeChamber n →ᵇ ℝ) :
    Continuous (nonnegativeScaledCubeTest m n f) := by
  let C : orderedNonnegativeChamber m → C(orderedUnitCube n, ℝ) :=
    fun x => (nonnegativeScaledCubeTest m n f x).toContinuousMap
  have hC : Continuous C := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact f.continuous.comp (continuous_orderedNonnegativeScaleCube m n)
  have h := (ContinuousMap.isometryEquivBoundedOfCompact (orderedUnitCube n) ℝ).continuous.comp hC
  exact h

lemma continuous_dixonAndersonNonnegativeOrderedKernel_integral (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (f : orderedNonnegativeChamber n →ᵇ ℝ) :
    Continuous (fun x => ∫ y, f y ∂dixonAndersonNonnegativeOrderedKernel n θ hθ x) := by
  have hfamily : Continuous (fun x : orderedNonnegativeChamber (n+1) =>
      dixonAndersonBoundaryFamily n θ hθ (orderedNonnegativeNormalize (n+1) x)) :=
    (continuous_dixonAndersonBoundaryFamily n θ hθ).comp (continuous_orderedNonnegativeNormalize (n+1))
  have h := (continuous_ordered_probability_integral_pair n).comp
    ((continuous_nonnegativeScaledCubeTest (n+1) n f).prodMk hfamily)
  have he (x : orderedNonnegativeChamber (n+1)) :
      (∫ y, f y ∂dixonAndersonNonnegativeOrderedKernel n θ hθ x) =
      ∫ y, nonnegativeScaledCubeTest (n+1) n f x y
        ∂(dixonAndersonBoundaryFamily n θ hθ (orderedNonnegativeNormalize (n+1) x) : Measure (orderedUnitCube n)) := by
    have hcube : Continuous (orderedNonnegativeScaleCube (n+1) n x) := by
      simpa only [Function.comp_def, id_eq] using
        (continuous_orderedNonnegativeScaleCube (n+1) n).comp (continuous_const.prodMk continuous_id)
    rw [dixonAndersonNonnegativeOrderedKernel_apply,
      integral_map hcube.measurable.aemeasurable f.continuous.aestronglyMeasurable]
    rfl
  simpa only [he, Function.comp_def] using h

lemma continuous_dixonAndersonNonnegativeKernel_integral (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (f : (Fin n → ℝ) →ᵇ ℝ) :
    Continuous (fun x => ∫ y, f y ∂dixonAndersonNonnegativeKernel n θ hθ x) := by
  have h := continuous_dixonAndersonNonnegativeOrderedKernel_integral n θ hθ
    (f.compContinuous ⟨Subtype.val, continuous_subtype_val⟩)
  simpa only [dixonAndersonNonnegativeKernel, Kernel.map_apply _ measurable_subtype_coe,
    integral_map measurable_subtype_coe.aemeasurable f.continuous.aestronglyMeasurable,
    BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk, Function.comp_def] using h

noncomputable def dixonAndersonNonnegativeFamily (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : orderedNonnegativeChamber (n+1)) : ProbabilityMeasure (orderedNonnegativeChamber n) :=
  ⟨dixonAndersonNonnegativeOrderedKernel n θ hθ x, inferInstance⟩

lemma continuous_dixonAndersonNonnegativeFamily (n : ℕ) (θ : ℝ) (hθ : 0 < θ) :
    Continuous (dixonAndersonNonnegativeFamily n θ hθ) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
  exact continuous_dixonAndersonNonnegativeOrderedKernel_integral n θ hθ

lemma dixonAndersonNonnegativeFamily_map (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : orderedNonnegativeChamber (n+1)) :
    (dixonAndersonNonnegativeFamily n θ hθ x : Measure (orderedNonnegativeChamber n)).map Subtype.val =
      dixonAndersonNonnegativeKernel n θ hθ x :=
  dixonAndersonNonnegativeOrderedKernel_map n θ hθ x

lemma dense_strict_orderedNonnegativeChamber (n : ℕ) :
    Dense {x : orderedNonnegativeChamber n | StrictMono x.val} := by
  intro x
  have hstrict (k : ℕ) : StrictMono (fun i : Fin n => x.val i + (1 / ((k : ℝ) + 1)) * (i.val : ℝ)) := by
    intro i j hij
    exact add_lt_add_of_le_of_lt (x.property.1 hij.le)
      (mul_lt_mul_of_pos_left (by exact_mod_cast hij) (by positivity))
  let a : ℕ → orderedNonnegativeChamber n := fun k =>
    ⟨fun i => x.val i + (1 / ((k : ℝ) + 1)) * (i.val : ℝ),
      (hstrict k).monotone, fun i => add_nonneg (x.property.2 i) (by positivity)⟩
  have ht : Tendsto a atTop (𝓝 x) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro i
    have hh := tendsto_const_nhds (x := x.val i) |>.add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (i.val : ℝ))
    simpa only [zero_mul, add_zero] using hh
  exact mem_closure_of_tendsto ht (Eventually.of_forall fun k => hstrict k)

lemma orderedNonnegative_continuous_eq_of_eq_strict
    {E : Type*} [TopologicalSpace E] [T2Space E] (n : ℕ)
    (F G : orderedNonnegativeChamber n → E) (hF : Continuous F) (hG : Continuous G)
    (hstrict : ∀ x : orderedNonnegativeChamber n, StrictMono x.val → F x = G x) : F = G := by
  funext x
  exact (dense_strict_orderedNonnegativeChamber n).induction hstrict (isClosed_eq hF hG) x

lemma dixonAndersonNonnegativeFamily_strict (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : orderedNonnegativeChamber (n+1)) (hx : StrictMono x.val) :
    (dixonAndersonNonnegativeFamily n θ hθ x : Measure (orderedNonnegativeChamber n)).map Subtype.val =
      dixonAndersonMeasureExpr n θ x.val := by
  rw [dixonAndersonNonnegativeFamily_map, dixonAndersonNonnegativeKernel_strict n θ hθ x hx]

lemma dixonAndersonNonnegativeFamily_unique (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (F : orderedNonnegativeChamber (n+1) → ProbabilityMeasure (orderedNonnegativeChamber n))
    (hF : Continuous F)
    (hstrict : ∀ x : orderedNonnegativeChamber (n+1), StrictMono x.val →
      (F x : Measure (orderedNonnegativeChamber n)).map Subtype.val = dixonAndersonMeasureExpr n θ x.val) :
    F = dixonAndersonNonnegativeFamily n θ hθ := by
  apply orderedNonnegative_continuous_eq_of_eq_strict (n+1) F _ hF
    (continuous_dixonAndersonNonnegativeFamily n θ hθ)
  intro x hx
  apply ProbabilityMeasure.toMeasure_injective
  apply (MeasurableEmbedding.subtype_coe (isClosed_orderedNonnegativeChamber n).measurableSet).map_injective
  exact (hstrict x hx).trans (dixonAndersonNonnegativeFamily_strict n θ hθ x hx).symm

lemma exists_unique_continuous_dixonAnderson_nonnegative_extension (n : ℕ) (θ : ℝ) (hθ : 0 < θ) :
    ∃! F : C(orderedNonnegativeChamber (n+1), ProbabilityMeasure (orderedNonnegativeChamber n)),
      ∀ x : orderedNonnegativeChamber (n+1), StrictMono x.val →
        (F x : Measure (orderedNonnegativeChamber n)).map Subtype.val = dixonAndersonMeasureExpr n θ x.val := by
  refine ⟨⟨dixonAndersonNonnegativeFamily n θ hθ, continuous_dixonAndersonNonnegativeFamily n θ hθ⟩,
    dixonAndersonNonnegativeFamily_strict n θ hθ, ?_⟩
  intro F hF
  apply DFunLike.coe_injective
  exact dixonAndersonNonnegativeFamily_unique n θ hθ F F.continuous hF

lemma dixonAndersonNonnegativeKernel_unique_of_feller (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (κ : Kernel (orderedNonnegativeChamber (n+1)) (Fin n → ℝ)) [IsMarkovKernel κ]
    (hκ : ∀ f : (Fin n → ℝ) →ᵇ ℝ, Continuous (fun x => ∫ y, f y ∂κ x))
    (hstrict : ∀ x : orderedNonnegativeChamber (n+1), StrictMono x.val → κ x = dixonAndersonMeasureExpr n θ x.val) :
    κ = dixonAndersonNonnegativeKernel n θ hθ := by
  ext1 x
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have he : (fun x => ∫ y, f y ∂κ x) =
      (fun x => ∫ y, f y ∂dixonAndersonNonnegativeKernel n θ hθ x) := by
    apply orderedNonnegative_continuous_eq_of_eq_strict (n+1) _ _ (hκ f)
      (continuous_dixonAndersonNonnegativeKernel_integral n θ hθ f)
    intro z hz
    rw [hstrict z hz, dixonAndersonNonnegativeKernel_strict n θ hθ z hz]
  exact congrFun he x

noncomputable def nonnegativeDixonAndersonLink (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (f : orderedNonnegativeChamber n →ᵇ ℝ) : orderedNonnegativeChamber (n+1) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => ∫ y, f y ∂dixonAndersonNonnegativeOrderedKernel n θ hθ x)
    (continuous_dixonAndersonNonnegativeOrderedKernel_integral n θ hθ f) ‖f‖
    (fun _x => f.norm_integral_le_norm _)

lemma nonnegativeDixonAndersonLink_apply (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (f : orderedNonnegativeChamber n →ᵇ ℝ) (x : orderedNonnegativeChamber (n+1)) :
    nonnegativeDixonAndersonLink n θ hθ f x =
      ∫ y, f y ∂dixonAndersonNonnegativeOrderedKernel n θ hθ x := rfl

lemma nonnegativeDixonAndersonLink_norm_le (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (f : orderedNonnegativeChamber n →ᵇ ℝ) : ‖nonnegativeDixonAndersonLink n θ hθ f‖ ≤ ‖f‖ := by
  apply (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr
  intro x
  exact f.norm_integral_le_norm _

lemma nonnegativeDixonAndersonLink_ambient (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (f : (Fin n → ℝ) →ᵇ ℝ) (x : orderedNonnegativeChamber (n+1)) :
    nonnegativeDixonAndersonLink n θ hθ (f.compContinuous ⟨Subtype.val, continuous_subtype_val⟩) x =
      ∫ y, f y ∂dixonAndersonNonnegativeKernel n θ hθ x := by
  rw [nonnegativeDixonAndersonLink_apply, dixonAndersonNonnegativeKernel,
    Kernel.map_apply _ measurable_subtype_coe,
    integral_map measurable_subtype_coe.aemeasurable f.continuous.aestronglyMeasurable]
  rfl

end LaguerreGeneral.Internal
