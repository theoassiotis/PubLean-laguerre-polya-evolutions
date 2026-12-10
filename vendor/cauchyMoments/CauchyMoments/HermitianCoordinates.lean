/- Entry coordinates and their Lebesgue measure on complex Hermitian matrices. -/
module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Algebra.Star.Module
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Linarith

public section
noncomputable section
open MeasureTheory Matrix
namespace CauchyMoments

abbrev HermitianMatrix (N : ℕ) : Type := selfAdjoint (Matrix (Fin N) (Fin N) ℂ)
abbrev HermitianUpperIndex (N : ℕ) := {ij : Fin N×Fin N // ij.1 < ij.2}
abbrev HermitianCoordinates (N : ℕ) := (Fin N → ℝ) × (HermitianUpperIndex N → ℝ×ℝ)

namespace HermitianMatrix

theorem isHermitian {N : ℕ} (H : HermitianMatrix N) :
    (H : Matrix (Fin N) (Fin N) ℂ).IsHermitian := H.property.isHermitian

theorem diagonal_real {N : ℕ} (H : HermitianMatrix N) (i : Fin N) :
    (((H : Matrix (Fin N) (Fin N) ℂ) i i).re : ℂ)=(H : Matrix (Fin N) (Fin N) ℂ) i i := by
  apply Complex.conj_eq_iff_re.mp
  exact (HermitianMatrix.isHermitian H).apply i i

end HermitianMatrix

@[expose] def hermitianToCoordinates {N : ℕ} (H : HermitianMatrix N) : HermitianCoordinates N :=
  (fun i => ((H : Matrix (Fin N) (Fin N) ℂ) i i).re,
    fun ij => (((H : Matrix (Fin N) (Fin N) ℂ) ij.val.1 ij.val.2).re,
      ((H : Matrix (Fin N) (Fin N) ℂ) ij.val.1 ij.val.2).im))

@[expose] def hermitianCoordinateMatrix {N : ℕ} (c : HermitianCoordinates N) :
    Matrix (Fin N) (Fin N) ℂ :=
  fun i j => if hij : i < j then Complex.mk (c.2 ⟨(i,j),hij⟩).1 (c.2 ⟨(i,j),hij⟩).2
    else if hji : j < i then star (Complex.mk (c.2 ⟨(j,i),hji⟩).1 (c.2 ⟨(j,i),hji⟩).2)
    else (c.1 i : ℂ)

theorem hermitianCoordinateMatrix_isHermitian {N : ℕ} (c : HermitianCoordinates N) :
    (hermitianCoordinateMatrix c).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  by_cases hij : i < j
  · have hji : ¬j < i := not_lt_of_ge hij.le
    simp only [hermitianCoordinateMatrix,dite_eq_left hij,dite_eq_right hji,star_star]
  · by_cases hji : j < i
    · simp only [hermitianCoordinateMatrix,dite_eq_right hij,dite_eq_left hji]
    · have he : i=j := le_antisymm (le_of_not_gt hji) (le_of_not_gt hij)
      subst j
      simp only [hermitianCoordinateMatrix,lt_self_iff_false,dite_false]
      exact Complex.conj_ofReal _

@[expose] def hermitianFromCoordinates {N : ℕ} (c : HermitianCoordinates N) : HermitianMatrix N :=
  ⟨hermitianCoordinateMatrix c,(hermitianCoordinateMatrix_isHermitian c).isSelfAdjoint⟩

theorem hermitianFromCoordinates_diagonal {N : ℕ} (c : HermitianCoordinates N) (i : Fin N) :
    (hermitianFromCoordinates c : Matrix (Fin N) (Fin N) ℂ) i i=(c.1 i : ℂ) := by
  simp only [hermitianFromCoordinates,hermitianCoordinateMatrix,lt_self_iff_false,dite_false]

theorem hermitianFromCoordinates_upper {N : ℕ} (c : HermitianCoordinates N) (i j : Fin N) (hij : i < j) :
    (hermitianFromCoordinates c : Matrix (Fin N) (Fin N) ℂ) i j=
      Complex.mk (c.2 ⟨(i,j),hij⟩).1 (c.2 ⟨(i,j),hij⟩).2 := by
  simp only [hermitianFromCoordinates,hermitianCoordinateMatrix,dite_eq_left hij]

theorem hermitianFromCoordinates_lower {N : ℕ} (c : HermitianCoordinates N) (i j : Fin N) (hji : j < i) :
    (hermitianFromCoordinates c : Matrix (Fin N) (Fin N) ℂ) i j=
      star (Complex.mk (c.2 ⟨(j,i),hji⟩).1 (c.2 ⟨(j,i),hji⟩).2) := by
  have hij : ¬i < j := not_lt_of_ge hji.le
  simp only [hermitianFromCoordinates,hermitianCoordinateMatrix,dite_eq_right hij,dite_eq_left hji]

theorem hermitianFromCoordinates_toCoordinates {N : ℕ} (H : HermitianMatrix N) :
    hermitianFromCoordinates (hermitianToCoordinates H)=H := by
  apply Subtype.ext
  ext i j
  by_cases hij : i < j
  · rw [hermitianFromCoordinates_upper _ i j hij]
    exact Complex.eta _
  · by_cases hji : j < i
    · rw [hermitianFromCoordinates_lower _ i j hji]
      simp only [hermitianToCoordinates,Complex.eta]
      exact (HermitianMatrix.isHermitian H).apply i j
    · have he : i=j := le_antisymm (le_of_not_gt hji) (le_of_not_gt hij)
      subst j
      rw [hermitianFromCoordinates_diagonal]
      exact HermitianMatrix.diagonal_real H i

theorem hermitianToCoordinates_fromCoordinates {N : ℕ} (c : HermitianCoordinates N) :
    hermitianToCoordinates (hermitianFromCoordinates c)=c := by
  apply Prod.ext
  · funext i
    simp only [hermitianToCoordinates,hermitianFromCoordinates_diagonal,Complex.ofReal_re]
  · funext ij
    rcases ij with ⟨⟨i,j⟩,hij⟩
    simp only [hermitianToCoordinates,hermitianFromCoordinates_upper _ i j hij]

@[expose] def hermitianCoordinateEquiv (N : ℕ) : HermitianMatrix N ≃ₗ[ℝ] HermitianCoordinates N where
  toFun := hermitianToCoordinates
  invFun := hermitianFromCoordinates
  left_inv := hermitianFromCoordinates_toCoordinates
  right_inv := hermitianToCoordinates_fromCoordinates
  map_add' H K := by
    apply Prod.ext
    · funext i
      simp only [hermitianToCoordinates,AddSubgroup.coe_add,Matrix.add_apply,Complex.add_re,Prod.fst_add,Pi.add_apply]
    · funext ij
      apply Prod.ext
      · simp only [hermitianToCoordinates,AddSubgroup.coe_add,Matrix.add_apply,Complex.add_re,Prod.snd_add,Pi.add_apply,Prod.fst_add]
      · simp only [hermitianToCoordinates,AddSubgroup.coe_add,Matrix.add_apply,Complex.add_im,Prod.snd_add,Pi.add_apply]
  map_smul' r H := by
    apply Prod.ext
    · funext i
      change ((r • (H : Matrix (Fin N) (Fin N) ℂ)) i i).re=
        r*((H : Matrix (Fin N) (Fin N) ℂ) i i).re
      simp only [Matrix.smul_apply,Complex.smul_re,smul_eq_mul]
    · funext ij
      apply Prod.ext
      · change ((r • (H : Matrix (Fin N) (Fin N) ℂ)) ij.val.1 ij.val.2).re=
          r*((H : Matrix (Fin N) (Fin N) ℂ) ij.val.1 ij.val.2).re
        simp only [Matrix.smul_apply,Complex.smul_re,smul_eq_mul]
      · change ((r • (H : Matrix (Fin N) (Fin N) ℂ)) ij.val.1 ij.val.2).im=
          r*((H : Matrix (Fin N) (Fin N) ℂ) ij.val.1 ij.val.2).im
        simp only [Matrix.smul_apply,Complex.smul_im,smul_eq_mul]

instance hermitianMatrix_continuousSMul (N : ℕ) : ContinuousSMul ℝ (HermitianMatrix N) where
  continuous_smul := by
    apply Continuous.subtype_mk
    exact continuous_fst.smul (continuous_subtype_val.comp continuous_snd)

instance hermitianMatrix_finiteDimensional (N : ℕ) : FiniteDimensional ℝ (HermitianMatrix N) :=
  (hermitianCoordinateEquiv N).symm.finiteDimensional

@[expose] def hermitianCoordinateContinuousEquiv (N : ℕ) :
    HermitianMatrix N ≃L[ℝ] HermitianCoordinates N :=
  (hermitianCoordinateEquiv N).toContinuousLinearEquiv

@[expose] def hermitianCoordinateMeasurableEquiv (N : ℕ) :
    HermitianMatrix N ≃ᵐ HermitianCoordinates N :=
  (hermitianCoordinateContinuousEquiv N).toHomeomorph.toMeasurableEquiv

theorem hermitianCoordinateMeasurableEquiv_apply (N : ℕ) (H : HermitianMatrix N) :
    hermitianCoordinateMeasurableEquiv N H=hermitianToCoordinates H := rfl

theorem hermitianCoordinateMeasurableEquiv_symm_apply (N : ℕ) (c : HermitianCoordinates N) :
    (hermitianCoordinateMeasurableEquiv N).symm c=hermitianFromCoordinates c := rfl

/-- Entry-coordinate Lebesgue measure: one real diagonal coordinate and
one real/imaginary pair for each strictly upper-triangular entry. -/
@[expose] def hermitianEntryMeasure (N : ℕ) : Measure (HermitianMatrix N) :=
  Measure.map (hermitianCoordinateMeasurableEquiv N).symm volume

instance hermitianEntryMeasure_sigmaFinite (N : ℕ) : SigmaFinite (hermitianEntryMeasure N) :=
  (hermitianCoordinateMeasurableEquiv N).symm.sigmaFinite_map

theorem integrable_hermitianEntryMeasure_iff {E : Type*} [NormedAddCommGroup E]
    (N : ℕ) (f : HermitianMatrix N → E) :
    Integrable f (hermitianEntryMeasure N) ↔
      Integrable (fun c : HermitianCoordinates N => f (hermitianFromCoordinates c)) := by
  simpa only [hermitianEntryMeasure,Function.comp_def,hermitianCoordinateMeasurableEquiv_symm_apply] using
    integrable_map_equiv (hermitianCoordinateMeasurableEquiv N).symm f

theorem map_hermitianEntryMeasure_coordinates (N : ℕ) :
    Measure.map (hermitianCoordinateMeasurableEquiv N) (hermitianEntryMeasure N)=volume := by
  rw [hermitianEntryMeasure,Measure.map_map
    (hermitianCoordinateMeasurableEquiv N).measurable
    (hermitianCoordinateMeasurableEquiv N).symm.measurable]
  simp only [Function.comp_def,MeasurableEquiv.apply_symm_apply,Measure.map_id']

theorem integral_hermitianEntryMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (N : ℕ) (f : HermitianMatrix N → E) :
    (∫ H, f H ∂hermitianEntryMeasure N)=
      ∫ c : HermitianCoordinates N, f (hermitianFromCoordinates c) := by
  simpa only [hermitianEntryMeasure,hermitianCoordinateMeasurableEquiv_symm_apply] using
    integral_map_equiv (hermitianCoordinateMeasurableEquiv N).symm f

/-- The real diagonal matrix, as an element of the actual Hermitian space. -/
@[expose] def hermitianDiagonal {N : ℕ} (x : Fin N → ℝ) : HermitianMatrix N :=
  ⟨Matrix.diagonal (fun i => (x i : ℂ)),
    (Matrix.isHermitian_diagonal_iff.mpr (fun i => by
      change star (x i : ℂ)=(x i : ℂ)
      exact Complex.conj_ofReal _)).isSelfAdjoint⟩

instance hermitianUpperIndex_one_isEmpty : IsEmpty (HermitianUpperIndex 1) := by
  refine ⟨?_⟩
  rintro ⟨⟨i,j⟩,hij⟩
  have hi : i=0 := Subsingleton.elim _ _
  have hj : j=0 := Subsingleton.elim _ _
  subst i
  subst j
  exact lt_irrefl _ hij

/-- In dimension one the sole real matrix entry is the entire Hermitian
space; the inverse is the literal diagonal matrix. -/
@[expose] def hermitianOneRealEquiv : HermitianMatrix 1 ≃ₗ[ℝ] ℝ where
  toFun H := ((H : Matrix (Fin 1) (Fin 1) ℂ) 0 0).re
  invFun x := hermitianDiagonal (fun _ : Fin 1 => x)
  left_inv H := by
    apply Subtype.ext
    ext i j
    have hi : i=0 := Subsingleton.elim _ _
    have hj : j=0 := Subsingleton.elim _ _
    subst i
    subst j
    simp only [hermitianDiagonal,Matrix.diagonal_apply_eq]
    exact HermitianMatrix.diagonal_real H 0
  right_inv x := by simp only [hermitianDiagonal,Matrix.diagonal_apply_eq,Complex.ofReal_re]
  map_add' H K := by
    simp only [AddSubgroup.coe_add,Matrix.add_apply,Complex.add_re]
  map_smul' r H := by
    change ((r • (H : Matrix (Fin 1) (Fin 1) ℂ)) 0 0).re=
      r*((H : Matrix (Fin 1) (Fin 1) ℂ) 0 0).re
    simp only [Matrix.smul_apply,Complex.smul_re,smul_eq_mul]

@[expose] def hermitianOneRealMeasurableEquiv : HermitianMatrix 1 ≃ᵐ ℝ :=
  hermitianOneRealEquiv.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv

theorem hermitianOneRealMeasurableEquiv_apply (H : HermitianMatrix 1) :
    hermitianOneRealMeasurableEquiv H=((H : Matrix (Fin 1) (Fin 1) ℂ) 0 0).re := rfl

theorem hermitianOneRealMeasurableEquiv_symm_apply (x : ℝ) :
    hermitianOneRealMeasurableEquiv.symm x=hermitianDiagonal (fun _ : Fin 1 => x) := rfl

private theorem map_hermitianCoordinates_one_real :
    Measure.map (fun c : HermitianCoordinates 1 => c.1 0) volume=volume := by
  have hmass : (volume : Measure (HermitianUpperIndex 1 → ℝ×ℝ)) Set.univ=1 := by
    rw [Measure.volume_pi_eq_dirac]
    exact measure_univ
  have hfst : Measure.map (Prod.fst : HermitianCoordinates 1 → (Fin 1 → ℝ)) volume=volume := by
    change Measure.map Prod.fst ((volume : Measure (Fin 1 → ℝ)).prod
      (volume : Measure (HermitianUpperIndex 1 → ℝ×ℝ)))=volume
    rw [Measure.map_fst_prod,hmass,one_smul]
  have heval : Measure.map (fun d : Fin 1 → ℝ => d 0) volume=volume :=
    (volume_preserving_piUnique (fun _ : Fin 1 => ℝ)).map_eq
  calc
    _ = Measure.map (fun d : Fin 1 → ℝ => d 0)
        (Measure.map (Prod.fst : HermitianCoordinates 1 → (Fin 1 → ℝ)) volume) :=
      by simpa only [Function.comp_def] using
        (Measure.map_map (μ := (volume : Measure (HermitianCoordinates 1)))
          (measurable_pi_apply 0) measurable_fst).symm
    _ = volume := by rw [hfst,heval]

/-- The source's entry-coordinate measure in dimension one is ordinary
real Lebesgue measure under the real diagonal entry. -/
theorem map_hermitianEntryMeasure_one_real :
    Measure.map hermitianOneRealMeasurableEquiv (hermitianEntryMeasure 1)=volume := by
  rw [hermitianEntryMeasure,Measure.map_map hermitianOneRealMeasurableEquiv.measurable
    (hermitianCoordinateMeasurableEquiv 1).symm.measurable]
  have he : hermitianOneRealMeasurableEquiv ∘ (hermitianCoordinateMeasurableEquiv 1).symm=
      (fun c : HermitianCoordinates 1 => c.1 0) := by
    funext c
    simp only [Function.comp_def,hermitianCoordinateMeasurableEquiv_symm_apply,
      hermitianOneRealMeasurableEquiv_apply,hermitianFromCoordinates_diagonal,Complex.ofReal_re]
  rw [he]
  exact map_hermitianCoordinates_one_real

theorem hermitianEntryMeasure_one_eq_map_real :
    hermitianEntryMeasure 1=Measure.map (fun x : ℝ => hermitianDiagonal (fun _ : Fin 1 => x)) volume := by
  have he := congrArg (Measure.map hermitianOneRealMeasurableEquiv.symm)
    map_hermitianEntryMeasure_one_real
  rw [Measure.map_map hermitianOneRealMeasurableEquiv.symm.measurable
    hermitianOneRealMeasurableEquiv.measurable] at he
  simp only [Function.comp_def,MeasurableEquiv.symm_apply_apply,Measure.map_id'] at he
  exact he

theorem integral_hermitianEntryMeasure_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : HermitianMatrix 1 → E) :
    (∫ H, f H ∂hermitianEntryMeasure 1)=
      ∫ x : ℝ, f (hermitianDiagonal (fun _ : Fin 1 => x)) := by
  rw [hermitianEntryMeasure_one_eq_map_real]
  have hfun : (hermitianOneRealMeasurableEquiv.symm : ℝ → HermitianMatrix 1)=
      (fun x : ℝ => hermitianDiagonal (fun _ : Fin 1 => x)) :=
    funext hermitianOneRealMeasurableEquiv_symm_apply
  simpa only [hfun] using integral_map_equiv hermitianOneRealMeasurableEquiv.symm f

theorem integrable_hermitianEntryMeasure_one_iff {E : Type*} [NormedAddCommGroup E]
    (f : HermitianMatrix 1 → E) :
    Integrable f (hermitianEntryMeasure 1) ↔
      Integrable (fun x : ℝ => f (hermitianDiagonal (fun _ : Fin 1 => x))) := by
  rw [hermitianEntryMeasure_one_eq_map_real]
  have hfun : (hermitianOneRealMeasurableEquiv.symm : ℝ → HermitianMatrix 1)=
      (fun x : ℝ => hermitianDiagonal (fun _ : Fin 1 => x)) :=
    funext hermitianOneRealMeasurableEquiv_symm_apply
  simpa only [hfun,Function.comp_def] using integrable_map_equiv hermitianOneRealMeasurableEquiv.symm f

end CauchyMoments
end
