module
public import CauchyMoments.HermitianCauchyBase
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Tactic.NormNum

/-!
# Actual Hermitian measure invariance

Unitary conjugation is an actual continuous real-linear equivalence. The
entry measure is additive Haar through its actual coordinates; testing the
Haar uniqueness scalar against the already normalized s=1 determinant
density proves it is one. Both the literal endpoint law and every existing
positive-parameter law are consequently invariant. No unitary Haar law is
used in this argument.
-/

public section
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal
namespace CauchyMoments

@[expose] def hermitianConjugationLinearEquiv {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) :
    HermitianMatrix N ≃ₗ[ℝ] HermitianMatrix N where
  toFun := hermitianConjugate U
  invFun := hermitianConjugate (star U)
  left_inv H := by
    apply Subtype.ext
    change (Unitary.conjStarAlgAut ℂ _ (star U)) ((Unitary.conjStarAlgAut ℂ _ U) _)=_
    rw [←Unitary.conjStarAlgAut_symm]
    exact (Unitary.conjStarAlgAut ℂ _ U).symm_apply_apply _
  right_inv H := by
    apply Subtype.ext
    change (Unitary.conjStarAlgAut ℂ _ U) ((Unitary.conjStarAlgAut ℂ _ (star U)) _)=_
    rw [←Unitary.conjStarAlgAut_symm]
    exact (Unitary.conjStarAlgAut ℂ _ U).apply_symm_apply _
  map_add' H K := Subtype.ext (map_add (Unitary.conjStarAlgAut ℂ _ U) _ _)
  map_smul' r H := by
    apply Subtype.ext
    exact map_smul (Unitary.conjStarAlgAut ℝ (Matrix (Fin N) (Fin N) ℂ) U) r (H:Matrix (Fin N) (Fin N) ℂ)

@[expose] def hermitianConjugationContinuousEquiv {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) :
    HermitianMatrix N ≃L[ℝ] HermitianMatrix N :=
  (hermitianConjugationLinearEquiv U).toContinuousLinearEquiv

instance hermitianMatrix_locallyCompactSpace (N : ℕ) : LocallyCompactSpace (HermitianMatrix N) :=
  (hermitianCoordinateContinuousEquiv N).toHomeomorph.locallyCompactSpace_iff.mpr inferInstance

instance hermitianMatrix_secondCountableTopology (N : ℕ) : SecondCountableTopology (HermitianMatrix N) :=
  (hermitianCoordinateContinuousEquiv N).toHomeomorph.secondCountableTopology

instance hermitianCoordinates_isAddHaarMeasure (N : ℕ) :
    Measure.IsAddHaarMeasure (volume : Measure (HermitianCoordinates N)) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  rw [Measure.volume_eq_prod]
  have hp : Measure.IsAddHaarMeasure (volume : Measure (HermitianUpperIndex N → ℝ × ℝ)) := by
    infer_instance
  exact Measure.prod.instIsAddHaarMeasure volume volume

instance hermitianEntryMeasure_isAddHaarMeasure (N : ℕ) :
    Measure.IsAddHaarMeasure (hermitianEntryMeasure N) := by
  change Measure.IsAddHaarMeasure (Measure.map (hermitianCoordinateContinuousEquiv N).symm volume)
  infer_instance

theorem map_hermitianEntryMeasure_conjugate {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) :
    Measure.map (hermitianConjugate U) (hermitianEntryMeasure N)=hermitianEntryMeasure N := by
  let e := hermitianConjugationContinuousEquiv U
  have he : (e : HermitianMatrix N → HermitianMatrix N)=hermitianConjugate U := rfl
  have hi : (∫⁻ H,ENNReal.ofReal (hermitianCauchyDensity 1 N (by norm_num) H)
      ∂hermitianEntryMeasure N)=1 := by
    have hm := hermitianCauchyMeasure_mass 1 N (by norm_num)
    rwa [hermitianCauchyMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at hm
  have hc := Measure.isAddLeftInvariant_eq_smul
    (Measure.map e (hermitianEntryMeasure N)) (hermitianEntryMeasure N)
  have hv := congrArg (fun μ : Measure (HermitianMatrix N) =>
    ∫⁻ H,ENNReal.ofReal (hermitianCauchyDensity 1 N (by norm_num) H) ∂μ) hc
  rw [lintegral_map (continuous_hermitianCauchyDensity 1 N (by norm_num)).measurable.ennreal_ofReal
      e.continuous.measurable,lintegral_smul_measure] at hv
  simp_rw [he,hermitianCauchyDensity_conjugate] at hv
  rw [hi,ENNReal.smul_def,smul_eq_mul,mul_one] at hv
  have hv' : (Measure.map e (hermitianEntryMeasure N)).addHaarScalarFactor (hermitianEntryMeasure N)=1 := by
    exact_mod_cast hv.symm
  rw [hv',one_smul] at hc
  simpa only [he] using hc

theorem measurePreserving_hermitianConjugate {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) :
    MeasurePreserving (hermitianConjugate U) (hermitianEntryMeasure N) (hermitianEntryMeasure N) :=
  ⟨(measurable_hermitianConjugate U),map_hermitianEntryMeasure_conjugate U⟩

theorem map_hermitianEntryMeasure_withDensity_conjugate {N : ℕ}
    (U : Matrix.unitaryGroup (Fin N) ℂ) (w : HermitianMatrix N → ℝ≥0∞)
    (hw : Measurable w) (hclass : HermitianClassFunction w) :
    Measure.map (hermitianConjugate U) ((hermitianEntryMeasure N).withDensity w)=
      (hermitianEntryMeasure N).withDensity w := by
  ext S hS
  rw [Measure.map_apply (measurable_hermitianConjugate U) hS,
    withDensity_apply _ ((measurable_hermitianConjugate U) hS),withDensity_apply _ hS]
  calc
    _ = ∫⁻ H in hermitianConjugate U ⁻¹' S,w (hermitianConjugate U H)
        ∂hermitianEntryMeasure N := by simp_rw [hclass U]
    _ = ∫⁻ H in S,w H ∂hermitianEntryMeasure N := by
      rw [←setLIntegral_map hS hw (measurable_hermitianConjugate U),map_hermitianEntryMeasure_conjugate]

theorem det_one_add_sq_hermitianConjugate {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (H : HermitianMatrix N) :
    Matrix.det (1+(hermitianConjugate U H:Matrix (Fin N) (Fin N) ℂ)^2)=
      Matrix.det (1+(H:Matrix (Fin N) (Fin N) ℂ)^2) := by
  let phi := Unitary.conjStarAlgAut ℂ (Matrix (Fin N) (Fin N) ℂ) U
  have he : 1+(hermitianConjugate U H:Matrix (Fin N) (Fin N) ℂ)^2=
      phi (1+(H:Matrix (Fin N) (Fin N) ℂ)^2) := by
    rw [map_add,map_one,map_pow]
    rfl
  rw [he,det_unitary_conjugation]

theorem hermitianCauchyBaseDensity_conjugate {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (H : HermitianMatrix N) :
    hermitianCauchyBaseDensity N (hermitianConjugate U H)=hermitianCauchyBaseDensity N H := by
  unfold hermitianCauchyBaseDensity
  rw [det_one_add_sq_hermitianConjugate]

theorem map_hermitianCauchyBaseMeasure_conjugate {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) :
    Measure.map (hermitianConjugate U) (hermitianCauchyBaseMeasure N)=hermitianCauchyBaseMeasure N := by
  apply map_hermitianEntryMeasure_withDensity_conjugate U _
    (continuous_hermitianCauchyBaseDensity N).measurable.ennreal_ofReal
  intro V H
  exact congrArg ENNReal.ofReal (hermitianCauchyBaseDensity_conjugate V H)

theorem map_hermitianCauchyMeasure_conjugate {N : ℕ} (s : ℝ) (hs : 0<s)
    (U : Matrix.unitaryGroup (Fin N) ℂ) :
    Measure.map (hermitianConjugate U) (hermitianCauchyMeasure s N hs)=hermitianCauchyMeasure s N hs := by
  apply map_hermitianEntryMeasure_withDensity_conjugate U _
    (continuous_hermitianCauchyDensity s N hs).measurable.ennreal_ofReal
  intro V H
  exact congrArg ENNReal.ofReal (hermitianCauchyDensity_conjugate s N hs V H)

end CauchyMoments
end
