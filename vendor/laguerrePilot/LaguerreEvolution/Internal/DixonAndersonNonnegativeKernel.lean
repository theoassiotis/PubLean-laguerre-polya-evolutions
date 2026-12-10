module

public import LaguerreEvolution.Internal.NonnegativeOrderedChamber
public import LaguerreEvolution.Internal.DixonAndersonOrderedKernel
public import LaguerreEvolution.Internal.DixonAndersonBoundarySupport
public import LaguerreGeneral.Internal.ResidueLaw
public import LaguerreGeneral.Internal.GeneratorIntegrability
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic

/-! Actual Dixon–Anderson kernels on the unbounded nonnegative chamber.
The weak-upper fibers are positive rescalings of the unique compact boundary
family; strict-upper agreement is proved through the actual residue chart. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace LaguerreGeneral.Internal

lemma residueWeightExpr_pos_smul (n : ℕ) (R : ℝ) (hR : R ≠ 0)
    (x : Fin (n+1) → ℝ) (y : Fin n → ℝ) (j : Fin (n+1)) :
    residueWeightExpr n (fun i => R * x i) (fun i => R * y i) j = residueWeightExpr n x y j := by
  rw [residueWeightExpr_eq_prod, residueWeightExpr_eq_prod]
  simp_rw [← mul_sub]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.card_erase_of_mem (Finset.mem_univ j), Nat.add_sub_cancel]
  exact mul_div_mul_left _ _ (pow_ne_zero n hR)

lemma residueChart_pos_smul (n : ℕ) (R : ℝ) (hR : R ≠ 0)
    (x : Fin (n+1) → ℝ) (y : Fin n → ℝ) :
    residueChart n (fun i => R * x i) (fun i => R * y i) = residueChart n x y := by
  funext i
  exact residueWeightExpr_pos_smul n R hR x y i.castSucc

lemma measure_eq_of_residueChart_map_eq (n : ℕ) (x : Fin (n+1) → ℝ) (hx : StrictMono x)
    (μ ν : Measure (Fin n → ℝ))
    (hμ : ∀ᵐ y ∂μ, y ∈ strictInterlacingSet n x)
    (hν : ∀ᵐ y ∂ν, y ∈ strictInterlacingSet n x)
    (hmap : μ.map (residueChart n x) = ν.map (residueChart n x)) : μ = ν := by
  let s := strictInterlacingSet n x
  have hs : MeasurableSet s := (isOpen_strictInterlacingSet n x).measurableSet
  have he : MeasurableEmbedding (s.domRestrict (residueChart n x)) :=
    ContinuousOn.measurableEmbedding hs (continuous_residueChart n x).continuousOn
      (residueChart_injOn n x hx)
  have heq : μ.comap (Subtype.val : s → Fin n → ℝ) = ν.comap (Subtype.val : s → Fin n → ℝ) := by
    apply he.map_injective
    have hcomp : s.domRestrict (residueChart n x) = residueChart n x ∘ (Subtype.val : s → Fin n → ℝ) := rfl
    rw [hcomp, ← Measure.map_map (continuous_residueChart n x).measurable measurable_subtype_coe,
      ← Measure.map_map (continuous_residueChart n x).measurable measurable_subtype_coe,
      map_comap_subtype_coe hs, map_comap_subtype_coe hs,
      Measure.restrict_eq_self_of_ae_mem hμ, Measure.restrict_eq_self_of_ae_mem hν]
    exact hmap
  have hm := congrArg (Measure.map (Subtype.val : s → Fin n → ℝ)) heq
  rw [map_comap_subtype_coe hs, map_comap_subtype_coe hs] at hm
  change μ.restrict (strictInterlacingSet n x) = ν.restrict (strictInterlacingSet n x) at hm
  simpa only [Measure.restrict_eq_self_of_ae_mem hμ, Measure.restrict_eq_self_of_ae_mem hν] using hm

lemma dixonAndersonMeasureExpr_map_pos_smul (n : ℕ) (θ R : ℝ) (hR : 0 < R)
    (x : Fin (n+1) → ℝ) (hx : StrictMono x) :
    (dixonAndersonMeasureExpr n θ x).map (fun y i => R * y i) =
      dixonAndersonMeasureExpr n θ (fun i => R * x i) := by
  have hscale : Measurable (fun y : Fin n → ℝ => fun i => R * y i) := by fun_prop
  have hxs : StrictMono (fun i => R * x i) := fun i j hij => mul_lt_mul_of_pos_left (hx hij) hR
  apply measure_eq_of_residueChart_map_eq n (fun i => R * x i) hxs
  · apply (ae_map_iff hscale.aemeasurable (isOpen_strictInterlacingSet n (fun i => R * x i)).measurableSet).mpr
    exact (dixonAndersonMeasureExpr_ae_strictInterlacing n θ x).mono fun y hy i =>
      ⟨mul_lt_mul_of_pos_left (hy i).1 hR, mul_lt_mul_of_pos_left (hy i).2 hR⟩
  · exact dixonAndersonMeasureExpr_ae_strictInterlacing n θ _
  · rw [Measure.map_map (continuous_residueChart n _).measurable hscale]
    have he : residueChart n (fun i => R * x i) ∘ (fun y i => R * y i) = residueChart n x :=
      funext fun y => residueChart_pos_smul n R hR.ne' x y
    rw [he, dixonAnderson_map_residueChart n θ x hx,
      dixonAnderson_map_residueChart n θ _ hxs]

noncomputable def dixonAndersonNonnegativeOrderedKernel (n : ℕ) (θ : ℝ) (hθ : 0 < θ) :
    Kernel (orderedNonnegativeChamber (n+1)) (orderedNonnegativeChamber n) :=
  ((Kernel.id : Kernel (orderedNonnegativeChamber (n+1)) (orderedNonnegativeChamber (n+1))).prod
    ((dixonAndersonOrderedKernel n θ hθ).comap (orderedNonnegativeNormalize (n+1))
      (continuous_orderedNonnegativeNormalize (n+1)).measurable)).map
        (fun p => orderedNonnegativeScaleCube (n+1) n p.1 p.2)

instance dixonAndersonNonnegativeOrderedKernel_isMarkov (n : ℕ) (θ : ℝ) (hθ : 0 < θ) :
    IsMarkovKernel (dixonAndersonNonnegativeOrderedKernel n θ hθ) := by
  apply Kernel.IsMarkovKernel.map
  exact (continuous_orderedNonnegativeScaleCube (n+1) n).measurable

lemma dixonAndersonNonnegativeOrderedKernel_apply (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : orderedNonnegativeChamber (n+1)) :
    dixonAndersonNonnegativeOrderedKernel n θ hθ x =
      (dixonAndersonBoundaryFamily n θ hθ (orderedNonnegativeNormalize (n+1) x) : Measure (orderedUnitCube n)).map
        (orderedNonnegativeScaleCube (n+1) n x) := by
  rw [dixonAndersonNonnegativeOrderedKernel, Kernel.map_apply _
    (continuous_orderedNonnegativeScaleCube (n+1) n).measurable, Kernel.prod_apply,
    Kernel.id_apply, Kernel.comap_apply, Measure.dirac_prod,
    Measure.map_map (continuous_orderedNonnegativeScaleCube (n+1) n).measurable measurable_prodMk_left]
  rfl

noncomputable def dixonAndersonNonnegativeKernel (n : ℕ) (θ : ℝ) (hθ : 0 < θ) :
    Kernel (orderedNonnegativeChamber (n+1)) (Fin n → ℝ) :=
  (dixonAndersonNonnegativeOrderedKernel n θ hθ).map Subtype.val

instance dixonAndersonNonnegativeKernel_isMarkov (n : ℕ) (θ : ℝ) (hθ : 0 < θ) :
    IsMarkovKernel (dixonAndersonNonnegativeKernel n θ hθ) :=
  Kernel.IsMarkovKernel.map _ measurable_subtype_coe

lemma dixonAndersonNonnegativeKernel_apply (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : orderedNonnegativeChamber (n+1)) :
    dixonAndersonNonnegativeKernel n θ hθ x =
      (dixonAndersonBoundaryKernel n θ hθ (orderedNonnegativeNormalize (n+1) x)).map
        (fun y i => orderedNonnegativeScale (n+1) x * y i) := by
  have hcube : Continuous (orderedNonnegativeScaleCube (n+1) n x) := by
    simpa only [Function.comp_def, id_eq] using
      (continuous_orderedNonnegativeScaleCube (n+1) n).comp (continuous_const.prodMk continuous_id)
  have hscale : Measurable (fun y : Fin n → ℝ => fun i => orderedNonnegativeScale (n+1) x * y i) := by fun_prop
  rw [dixonAndersonNonnegativeKernel, Kernel.map_apply _ measurable_subtype_coe,
    dixonAndersonNonnegativeOrderedKernel_apply, dixonAndersonBoundaryKernel_apply,
    Measure.map_map measurable_subtype_coe hcube.measurable,
    Measure.map_map hscale measurable_subtype_coe]
  rfl

lemma dixonAndersonNonnegativeKernel_ae_orderedNonnegative (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : orderedNonnegativeChamber (n+1)) :
    ∀ᵐ y ∂dixonAndersonNonnegativeKernel n θ hθ x, y ∈ orderedNonnegativeChamber n := by
  rw [dixonAndersonNonnegativeKernel, Kernel.map_apply _ measurable_subtype_coe]
  exact (ae_map_iff measurable_subtype_coe.aemeasurable
    (isClosed_orderedNonnegativeChamber n).measurableSet).mpr (Eventually.of_forall fun y => y.property)

lemma dixonAndersonNonnegativeKernel_ae_interlacing (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : orderedNonnegativeChamber (n+1)) :
    ∀ᵐ y ∂dixonAndersonNonnegativeKernel n θ hθ x, y ∈ interlacingRegion n x.val := by
  rw [dixonAndersonNonnegativeKernel_apply]
  have hscale : Measurable (fun y : Fin n → ℝ => fun i => orderedNonnegativeScale (n+1) x * y i) := by fun_prop
  apply (ae_map_iff hscale.aemeasurable (measurableSet_interlacingRegion n x.val)).mpr
  filter_upwards [dixonAndersonBoundaryKernel_ae_interlacing n θ hθ (orderedNonnegativeNormalize (n+1) x)] with y hy
  intro i
  have hlo := mul_le_mul_of_nonneg_left (hy i).1 (orderedNonnegativeScale_pos (n+1) x).le
  have hhi := mul_le_mul_of_nonneg_left (hy i).2 (orderedNonnegativeScale_pos (n+1) x).le
  have he := orderedNonnegativeScale_mul_normalize (n+1) x
  exact ⟨by simpa only [congrFun he i.castSucc] using hlo,
    by simpa only [congrFun he i.succ] using hhi⟩

lemma dixonAndersonNonnegativeKernel_strict (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : orderedNonnegativeChamber (n+1)) (hx : StrictMono x.val) :
    dixonAndersonNonnegativeKernel n θ hθ x = dixonAndersonMeasureExpr n θ x.val := by
  let z : strictOrderedUnitCube (n+1) :=
    ⟨(orderedNonnegativeNormalize (n+1) x).val,
      orderedNonnegativeNormalize_strictMono (n+1) x hx, (orderedNonnegativeNormalize (n+1) x).property.2⟩
  have hz : orderedNonnegativeNormalize (n+1) x = strictOrderedCubeInclusion (n+1) z := rfl
  rw [dixonAndersonNonnegativeKernel_apply, hz, dixonAndersonBoundaryKernel_strict]
  calc
    _ = dixonAndersonMeasureExpr n θ (fun i => orderedNonnegativeScale (n+1) x * z.val i) :=
      dixonAndersonMeasureExpr_map_pos_smul n θ _ (orderedNonnegativeScale_pos (n+1) x) z.val z.property.1
    _ = dixonAndersonMeasureExpr n θ x.val := by
      congr 1
      exact orderedNonnegativeScale_mul_normalize (n+1) x

lemma dixonAndersonNonnegativeOrderedKernel_map (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : orderedNonnegativeChamber (n+1)) :
    (dixonAndersonNonnegativeOrderedKernel n θ hθ x).map Subtype.val =
      dixonAndersonNonnegativeKernel n θ hθ x := by
  exact (Kernel.map_apply _ measurable_subtype_coe x).symm

lemma dixonAndersonNonnegativeKernel_polynomial_integrable (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : orderedNonnegativeChamber (n+1)) (p : MvPolynomial (Fin n) ℝ) :
    Integrable (fun y => MvPolynomial.eval y p) (dixonAndersonNonnegativeKernel n θ hθ x) := by
  have hi := p.continuous_eval.continuousOn.integrableOn_compact
    (μ := dixonAndersonNonnegativeKernel n θ hθ x) (isCompact_interlacingRegion n x.val)
  change Integrable _ ((dixonAndersonNonnegativeKernel n θ hθ x).restrict (interlacingRegion n x.val)) at hi
  simpa only [Measure.restrict_eq_self_of_ae_mem (dixonAndersonNonnegativeKernel_ae_interlacing n θ hθ x)] using hi

lemma integral_dixonAndersonMeasureExpr_pos_smul (n : ℕ) (θ R : ℝ) (hR : 0 < R)
    (x : Fin (n+1) → ℝ) (hx : StrictMono x) (f : (Fin n → ℝ) → ℝ) (hf : Continuous f) :
    (∫ y, f y ∂dixonAndersonMeasureExpr n θ (fun i => R * x i)) =
      ∫ y, f (fun i => R * y i) ∂dixonAndersonMeasureExpr n θ x := by
  rw [← dixonAndersonMeasureExpr_map_pos_smul n θ R hR x hx,
    integral_map (by fun_prop : Measurable (fun y : Fin n → ℝ => fun i => R * y i)).aemeasurable
      hf.aestronglyMeasurable]

lemma dixonAndersonNonnegativeKernel_collapsed (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (x : orderedNonnegativeChamber (n+1)) (c : ℝ) (hx : x.val = fun _ => c) :
    dixonAndersonNonnegativeKernel n θ hθ x = Measure.dirac (fun _ : Fin n => c) := by
  have heq : (id : (Fin n → ℝ) → Fin n → ℝ) =ᵐ[dixonAndersonNonnegativeKernel n θ hθ x]
      (fun _ => fun _ => c) := by
    apply (dixonAndersonNonnegativeKernel_ae_interlacing n θ hθ x).mono
    intro y hy
    funext i
    have hlo : c ≤ y i := by simpa only [hx] using (hy i).1
    have hhi : y i ≤ c := by simpa only [hx] using (hy i).2
    exact le_antisymm hhi hlo
  calc
    _ = (dixonAndersonNonnegativeKernel n θ hθ x).map id := by rw [Measure.map_id]
    _ = (dixonAndersonNonnegativeKernel n θ hθ x).map (fun _ => fun _ : Fin n => c) := Measure.map_congr heq
    _ = Measure.dirac (fun _ : Fin n => c) := by simp

end LaguerreGeneral.Internal
