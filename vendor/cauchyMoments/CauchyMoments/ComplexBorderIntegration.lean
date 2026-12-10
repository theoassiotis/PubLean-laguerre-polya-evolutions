/- Unitary and squared-radius integration on the actual complex border. -/
module
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Complex border changes of variables

The complex unitary matrix action on `Fin n → C` is the literal `mulVec` map.
Its real determinant is one, so it preserves standard complex product Lebesgue
measure. The integral roots apply to this actual action.

The squared-radius pushforward on one complex coordinate is proved from the
exact Lebesgue volume of disks. Its finite product gives the phase factor
`pi^n`, and the real diagonal border coordinate is left fixed. The final
nonnegative integration theorem is precisely squared-radius polar integration
for tests which depend only on those radii. No Hermitian Weyl integration
formula or spectral pushforward is assumed here.
-/

public section
noncomputable section
open MeasureTheory Matrix Set
open scoped ENNReal
namespace CauchyMoments

/-- The actual complex unitary matrix action, regarded as a real linear equivalence. -/
@[expose] def complexUnitaryRealEquiv {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (Fin n → ℂ) ≃ₗ[ℝ] (Fin n → ℂ) :=
  (Matrix.UnitaryGroup.toLinearEquiv U).restrictScalars ℝ

@[simp] theorem complexUnitaryRealEquiv_apply {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n) ℂ) (z : Fin n → ℂ) :
    complexUnitaryRealEquiv U z=(U:Matrix (Fin n) (Fin n) ℂ).mulVec z := rfl

theorem complexUnitaryRealEquiv_det {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    LinearMap.det (complexUnitaryRealEquiv U : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ))=1 := by
  change LinearMap.det ((Matrix.toLin' (U:Matrix (Fin n) (Fin n) ℂ)).restrictScalars ℝ)=1
  rw [LinearMap.det_restrictScalars,LinearMap.det_toLin',Algebra.norm_complex_eq]
  change Complex.normSq (U:Matrix (Fin n) (Fin n) ℂ).det=1
  apply Complex.ofReal_injective
  rw [Complex.normSq_eq_conj_mul_self,Complex.ofReal_one]
  exact (Matrix.det_of_mem_unitary U.property).1

theorem complexUnitary_mulVec_measurePreserving {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n) ℂ) :
    MeasurePreserving (fun z : Fin n → ℂ => (U:Matrix (Fin n) (Fin n) ℂ).mulVec z) := by
  change MeasurePreserving (complexUnitaryRealEquiv U)
  refine ⟨(complexUnitaryRealEquiv U).toContinuousLinearEquiv.continuous.measurable,?_⟩
  change Measure.map (complexUnitaryRealEquiv U : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ)) volume=volume
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (by rw [complexUnitaryRealEquiv_det]; norm_num)]
  simp only [complexUnitaryRealEquiv_det,inv_one,abs_one,ENNReal.ofReal_one,one_smul]

theorem lintegral_complexUnitary_mulVec {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n) ℂ) (f : (Fin n → ℂ) → ℝ≥0∞) :
    (∫⁻ z : Fin n → ℂ, f ((U:Matrix (Fin n) (Fin n) ℂ).mulVec z))=∫⁻ z, f z := by
  exact (complexUnitary_mulVec_measurePreserving U).lintegral_comp_emb
    (complexUnitaryRealEquiv U).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding f

theorem integral_complexUnitary_mulVec {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Matrix.unitaryGroup (Fin n) ℂ) (f : (Fin n → ℂ) → E) :
    (∫ z : Fin n → ℂ, f ((U:Matrix (Fin n) (Fin n) ℂ).mulVec z))=∫ z, f z := by
  exact (complexUnitary_mulVec_measurePreserving U).integral_comp
    (complexUnitaryRealEquiv U).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding f

theorem complexBorderUnitary_measurePreserving {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n) ℂ) :
    MeasurePreserving
      (fun az : ℝ × (Fin n → ℂ) => (az.1,(U:Matrix (Fin n) (Fin n) ℂ).mulVec az.2)) := by
  exact (MeasurePreserving.id (volume : Measure ℝ)).prod
    (complexUnitary_mulVec_measurePreserving U)

private theorem volume_normSq_preimage_Iic (x : ℝ) :
    volume (Complex.normSq ⁻¹' Iic x)=ENNReal.ofReal Real.pi*ENNReal.ofReal x := by
  by_cases hx : 0≤x
  · have he : Complex.normSq ⁻¹' Iic x=Metric.closedBall (0:ℂ) (Real.sqrt x) := by
      ext z
      simp only [mem_preimage,mem_Iic,Metric.mem_closedBall,dist_zero_right]
      rw [Real.le_sqrt (norm_nonneg z) hx,←Complex.normSq_eq_norm_sq]
    rw [he,Complex.volume_closedBall,←ENNReal.ofReal_pow (Real.sqrt_nonneg x),Real.sq_sqrt hx]
    rw [show (NNReal.pi:ℝ≥0∞)=ENNReal.ofReal Real.pi by
      rw [←NNReal.coe_real_pi,ENNReal.ofReal_coe_nnreal]]
    exact mul_comm _ _
  · have hlt : x<0 := lt_of_not_ge hx
    have he : Complex.normSq ⁻¹' Iic x=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact not_le_of_gt (lt_of_lt_of_le hlt (Complex.normSq_nonneg z)) hz
    rw [he,measure_empty,ENNReal.ofReal_of_nonpos hlt.le,mul_zero]

/-- Squared complex radius pushes the standard complex Lebesgue measure to
`pi` times Lebesgue measure on the positive half-line. -/
theorem map_complex_normSq_volume :
    Measure.map Complex.normSq (volume : Measure ℂ)=
      ENNReal.ofReal Real.pi • (volume.restrict (Ioi (0:ℝ))) := by
  let μ := Measure.map Complex.normSq (volume : Measure ℂ)
  let ν := ENNReal.ofReal Real.pi • (volume.restrict (Ioi (0:ℝ)))
  have hμ (x : ℝ) : μ (Iic x)=ENNReal.ofReal Real.pi*ENNReal.ofReal x := by
    rw [show μ=Measure.map Complex.normSq volume from rfl,
      Measure.map_apply Complex.continuous_normSq.measurable measurableSet_Iic,
      volume_normSq_preimage_Iic]
  have hν (x : ℝ) : ν (Iic x)=ENNReal.ofReal Real.pi*ENNReal.ofReal x := by
    dsimp only [ν]
    rw [Measure.smul_apply,Measure.restrict_apply measurableSet_Iic,inter_comm,Ioi_inter_Iic,Real.volume_Ioc]
    simp only [sub_zero,smul_eq_mul]
  have hfin (x : ℝ) : μ (Iic x)≠∞ := by rw [hμ]; finiteness
  apply Measure.ext_of_Ioc' μ ν
  · intro a b hab
    exact ne_top_of_le_ne_top (hfin b) (measure_mono Ioc_subset_Iic_self)
  · intro a b hab
    rw [←Iic_sdiff_Iic,measure_sdiff (Iic_subset_Iic.mpr hab.le) nullMeasurableSet_Iic (hfin a),
      measure_sdiff (Iic_subset_Iic.mpr hab.le) nullMeasurableSet_Iic (by rw [hν]; finiteness),hμ,hμ,hν,hν]

/-- The vector of actual squared complex border radii. -/
@[expose] def complexSquaredRadii {n : ℕ} (z : Fin n → ℂ) : Fin n → ℝ :=
  fun i => Complex.normSq (z i)

theorem measurable_complexSquaredRadii (n : ℕ) :
    Measurable (@complexSquaredRadii n) := by
  apply Measurable.of_eval
  intro i
  exact Complex.continuous_normSq.measurable.comp (measurable_pi_apply i)

/-- Squared radii of the complex border have product Lebesgue measure with
exact phase factor `pi^n`, on the positive orthant. -/
theorem map_complexSquaredRadii_volume (n : ℕ) :
    Measure.map (@complexSquaredRadii n) (volume : Measure (Fin n → ℂ)) =
      (ENNReal.ofReal Real.pi)^n •
        (volume.restrict (Set.univ.pi (fun _ : Fin n => Ioi (0:ℝ)))) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let c := ENNReal.ofReal Real.pi
  have hpi : ENNReal.ofReal Real.pi=(NNReal.pi:ℝ≥0∞) := by
    rw [←NNReal.coe_real_pi,ENNReal.ofReal_coe_nnreal]
  let : SigmaFinite (c • μ) := by
    dsimp only [c]
    rw [hpi]
    exact SMul.sigmaFinite NNReal.pi
  let : SigmaFinite (Measure.map Complex.normSq (volume : Measure ℂ)) := by
    rw [map_complex_normSq_volume]
    exact (inferInstance : SigmaFinite (c • μ))
  have hm := Measure.pi_map_pi (μ:=fun _ : Fin n => (volume : Measure ℂ))
    (f:=fun _ : Fin n => Complex.normSq)
    (fun _ => Complex.continuous_normSq.measurable.aemeasurable)
  change (Measure.pi (fun _ : Fin n => (volume : Measure ℂ))).map
    (fun z i => Complex.normSq (z i))=_
  rw [hm]
  simp_rw [map_complex_normSq_volume]
  have hscale : Measure.pi (fun _ : Fin n => c • μ)=
      c^n • Measure.pi (fun _ : Fin n => μ) := by
    apply Measure.pi_eq
    intro S hS
    rw [Measure.smul_apply,Measure.pi_pi]
    simp only [Measure.smul_apply,smul_eq_mul]
    rw [Finset.prod_mul_distrib,Finset.prod_const]
    simp
  rw [hscale]
  congr 1
  exact (Measure.restrict_pi_pi (μ:=fun _ : Fin n => (volume : Measure ℝ)) (fun _ => Ioi (0:ℝ))).symm

theorem lintegral_complexSquaredRadii (n : ℕ) (f : (Fin n → ℝ) → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ z : Fin n → ℂ, f (complexSquaredRadii z)) =
      (ENNReal.ofReal Real.pi)^n *
        ∫⁻ r : Fin n → ℝ in Set.univ.pi (fun _ : Fin n => Ioi (0:ℝ)), f r := by
  rw [←lintegral_map hf (measurable_complexSquaredRadii n),map_complexSquaredRadii_volume,
    lintegral_smul_measure]
  rfl

/-- Squared-radius phase integration with the real diagonal border coordinate
left unchanged. The measures are standard complex product Lebesgue measures. -/
theorem lintegral_real_complexSquaredRadii (n : ℕ) (F : ℝ × (Fin n → ℝ) → ℝ≥0∞)
    (hF : Measurable F) :
    (∫⁻ a : ℝ, ∫⁻ z : Fin n → ℂ, F (a,complexSquaredRadii z)) =
      (ENNReal.ofReal Real.pi)^n *
        ∫⁻ a : ℝ, ∫⁻ r : Fin n → ℝ in Set.univ.pi (fun _ : Fin n => Ioi (0:ℝ)), F (a,r) := by
  have he (a : ℝ) := lintegral_complexSquaredRadii n (fun r => F (a,r))
    (hF.comp (measurable_const.prodMk measurable_id))
  simp_rw [he]
  exact lintegral_const_mul' _ _ (by finiteness)

/-- The map on the real/complex border itself, with the diagonal coordinate
fixed and the exact product-Lebesgue phase factor. -/
theorem map_real_complexSquaredRadii_volume (n : ℕ) :
    Measure.map (fun az : ℝ × (Fin n → ℂ) => (az.1,complexSquaredRadii az.2)) volume =
      (ENNReal.ofReal Real.pi)^n •
        ((volume : Measure ℝ).prod
          (volume.restrict (Set.univ.pi (fun _ : Fin n => Ioi (0:ℝ))))) := by
  change Measure.map (Prod.map id (@complexSquaredRadii n))
    ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℂ)))=_
  rw [←Measure.map_prod_map _ _ measurable_id (measurable_complexSquaredRadii n),
    Measure.map_id,map_complexSquaredRadii_volume,Measure.prod_smul_right]

/-- Polar integration of a nonnegative test on the actual real/complex border.
Only squared radii enter the test, so the angular variables integrate to `pi^n`. -/
theorem lintegral_complexBorderSquaredRadii (n : ℕ) (F : ℝ × (Fin n → ℝ) → ℝ≥0∞)
    (hF : Measurable F) :
    (∫⁻ az : ℝ × (Fin n → ℂ), F (az.1,complexSquaredRadii az.2)) =
      (ENNReal.ofReal Real.pi)^n *
        ∫⁻ a : ℝ, ∫⁻ r : Fin n → ℝ in Set.univ.pi (fun _ : Fin n => Ioi (0:ℝ)), F (a,r) := by
  have hg : Measurable (fun az : ℝ × (Fin n → ℂ) => (az.1,complexSquaredRadii az.2)) :=
    measurable_fst.prodMk ((measurable_complexSquaredRadii n).comp measurable_snd)
  calc
    _ = ∫⁻ x : ℝ × (Fin n → ℝ), F x ∂Measure.map
        (fun az : ℝ × (Fin n → ℂ) => (az.1,complexSquaredRadii az.2)) volume :=
      (lintegral_map hF hg).symm
    _ = _ := by
      rw [map_real_complexSquaredRadii_volume,lintegral_smul_measure]
      congr 1
      exact lintegral_prod F hF.aemeasurable

end CauchyMoments
end
