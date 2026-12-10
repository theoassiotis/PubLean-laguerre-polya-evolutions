/- Actual unitary conjugation and recursive Hermitian border class functions. -/
module
public import CauchyMoments.HermitianBorderCoordinates
public import CauchyMoments.ComplexBorderIntegration
public import Mathlib.Algebra.Star.UnitaryStarAlgAut
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.FunProp

/-!
# Conjugation on actual Hermitian matrices

The conjugation map is the restriction of the actual unitary star-algebra
automorphism to self-adjoint matrices. The literal block unitary `diag(1,U)`
intertwines it with the lower-left-column border constructor.

Integrating a nonnegative class function over the real/complex border leaves
a class function on the actual lower Hermitian block. Exact complex unitary
volume preservation proves this statement. Measurability follows from the
actual border measurable equivalence and Tonelli's theorem. No spectral
pushforward or Weyl integration identity is assumed.
-/

public section
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal
namespace CauchyMoments

/-- Actual unitary conjugation on the self-adjoint complex matrix carrier. -/
@[expose] def hermitianConjugate {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (H : HermitianMatrix n) : HermitianMatrix n :=
  ⟨Unitary.conjStarAlgAut ℂ _ U (H:Matrix (Fin n) (Fin n) ℂ),H.property.map _⟩

@[simp] theorem hermitianConjugate_coe {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (H : HermitianMatrix n) :
    (hermitianConjugate U H : Matrix (Fin n) (Fin n) ℂ) =
      (U:Matrix (Fin n) (Fin n) ℂ)*(H:Matrix (Fin n) (Fin n) ℂ)*
        star (U:Matrix (Fin n) (Fin n) ℂ) := rfl

theorem continuous_hermitianConjugate {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    Continuous (hermitianConjugate U) := by
  apply Continuous.subtype_mk
  change Continuous (fun H : HermitianMatrix n =>
    (U:Matrix (Fin n) (Fin n) ℂ)*(H:Matrix (Fin n) (Fin n) ℂ)*star (U:Matrix (Fin n) (Fin n) ℂ))
  exact (continuous_const.mul continuous_subtype_val).mul continuous_const

theorem measurable_hermitianConjugate {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    Measurable (hermitianConjugate U) := (continuous_hermitianConjugate U).measurable

theorem charpoly_hermitianConjugate {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (H : HermitianMatrix n) :
    (hermitianConjugate U H : Matrix (Fin n) (Fin n) ℂ).charpoly =
      (H:Matrix (Fin n) (Fin n) ℂ).charpoly := by
  rw [hermitianConjugate_coe,Matrix.charpoly_mul_comm,←mul_assoc,U.property.1,one_mul]

/-- A class function on the actual Hermitian carrier. -/
@[expose] def HermitianClassFunction {n : ℕ} {E : Type*} (F : HermitianMatrix n → E) : Prop :=
  ∀ (U : Matrix.unitaryGroup (Fin n) ℂ) (H : HermitianMatrix n), F (hermitianConjugate U H)=F H

/-- The literal block matrix `diag(1,U)`, with the distinguished first coordinate. -/
@[expose] def hermitianBorderUnitaryMatrix {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  fun i j => Fin.cases (Fin.cases 1 (fun _ => 0) j)
    (fun i => Fin.cases 0 (fun j => U i j) j) i

@[simp] theorem hermitianBorderUnitaryMatrix_zero_zero {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) :
    hermitianBorderUnitaryMatrix U 0 0=1 := rfl
@[simp] theorem hermitianBorderUnitaryMatrix_zero_succ {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    hermitianBorderUnitaryMatrix U 0 j.succ=0 := rfl
@[simp] theorem hermitianBorderUnitaryMatrix_succ_zero {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    hermitianBorderUnitaryMatrix U i.succ 0=0 := rfl
@[simp] theorem hermitianBorderUnitaryMatrix_succ_succ {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    hermitianBorderUnitaryMatrix U i.succ j.succ=U i j := rfl

theorem hermitianBorderUnitaryMatrix_mul {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℂ) :
    hermitianBorderUnitaryMatrix U*hermitianBorderUnitaryMatrix V =
      hermitianBorderUnitaryMatrix (U*V) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [Matrix.mul_apply,Fin.sum_univ_succ]
  · refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [Matrix.mul_apply,Fin.sum_univ_succ]

theorem hermitianBorderUnitaryMatrix_star {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) :
    star (hermitianBorderUnitaryMatrix U)=hermitianBorderUnitaryMatrix (star U) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j <;> simp [Matrix.star_apply]
  · refine Fin.cases ?_ (fun j => ?_) j <;> simp [Matrix.star_apply]

theorem hermitianBorderUnitaryMatrix_one (n : ℕ) :
    hermitianBorderUnitaryMatrix (1:Matrix (Fin n) (Fin n) ℂ)=1 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j <;> simp [eq_comm,Fin.succ_ne_zero]
  · refine Fin.cases ?_ (fun j => ?_) j <;> simp [Matrix.one_apply,Fin.succ_ne_zero]

/-- The actual block matrix is unitary because its lower block is unitary. -/
@[expose] def hermitianBorderUnitary {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    Matrix.unitaryGroup (Fin (n+1)) ℂ :=
  ⟨hermitianBorderUnitaryMatrix U,by
    constructor
    · rw [hermitianBorderUnitaryMatrix_star,hermitianBorderUnitaryMatrix_mul,U.property.1,
        hermitianBorderUnitaryMatrix_one]
    · rw [hermitianBorderUnitaryMatrix_star,hermitianBorderUnitaryMatrix_mul,U.property.2,
        hermitianBorderUnitaryMatrix_one]⟩

@[simp] theorem hermitianBorderUnitary_coe {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (hermitianBorderUnitary U : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)=hermitianBorderUnitaryMatrix U := rfl

theorem hermitianBorder_conjugate {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (B : HermitianMatrix n) (a : ℝ) (z : Fin n → ℂ) :
    hermitianBorder (hermitianConjugate U B) a ((U:Matrix (Fin n) (Fin n) ℂ).mulVec z) =
      hermitianConjugate (hermitianBorderUnitary U) (hermitianBorder B a z) := by
  apply Subtype.ext
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp [hermitianConjugate_coe,Matrix.mul_apply,Fin.sum_univ_succ,hermitianBorderUnitaryMatrix_star]
    · simp [hermitianConjugate_coe,Matrix.mul_apply,Fin.sum_univ_succ,hermitianBorderUnitaryMatrix_star,
        Matrix.mulVec,dotProduct,star_sum,star_mul]
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp [hermitianConjugate_coe,Matrix.mul_apply,Fin.sum_univ_succ,hermitianBorderUnitaryMatrix_star,
        Matrix.mulVec,dotProduct]
    · simp [hermitianConjugate_coe,Matrix.mul_apply,Fin.sum_univ_succ,hermitianBorderUnitaryMatrix_star]

/-- Integrating the literal real/complex border while leaving its Hermitian
lower block fixed. -/
@[expose] def hermitianBorderIntegral {n : ℕ} (F : HermitianMatrix (n+1) → ℝ≥0∞)
    (B : HermitianMatrix n) : ℝ≥0∞ :=
  ∫⁻ a : ℝ, ∫⁻ z : Fin n → ℂ, F (hermitianBorder B a z)

theorem hermitianBorderIntegral_conjugate {n : ℕ} (F : HermitianMatrix (n+1) → ℝ≥0∞)
    (hF : HermitianClassFunction F) (U : Matrix.unitaryGroup (Fin n) ℂ) (B : HermitianMatrix n) :
    hermitianBorderIntegral F (hermitianConjugate U B)=hermitianBorderIntegral F B := by
  unfold hermitianBorderIntegral
  apply lintegral_congr
  intro a
  calc
    _ = ∫⁻ z : Fin n → ℂ,
        F (hermitianBorder (hermitianConjugate U B) a ((U:Matrix (Fin n) (Fin n) ℂ).mulVec z)) :=
      (lintegral_complexUnitary_mulVec U
        (fun z => F (hermitianBorder (hermitianConjugate U B) a z))).symm
    _ = _ := by
      apply lintegral_congr
      intro z
      rw [hermitianBorder_conjugate]
      exact hF (hermitianBorderUnitary U) (hermitianBorder B a z)

theorem HermitianClassFunction.hermitianBorderIntegral {n : ℕ}
    {F : HermitianMatrix (n+1) → ℝ≥0∞} (hF : HermitianClassFunction F) :
    HermitianClassFunction (hermitianBorderIntegral F) := by
  intro U B
  exact hermitianBorderIntegral_conjugate F hF U B

theorem measurable_hermitianBorderIntegral {n : ℕ}
    (F : HermitianMatrix (n+1) → ℝ≥0∞) (hF : Measurable F) :
    Measurable (hermitianBorderIntegral F) := by
  have hborder : Measurable (fun c : HermitianMatrix n × (ℝ × (Fin n → ℂ)) =>
      hermitianBorder c.1 c.2.1 c.2.2) := (hermitianBorderMeasurableEquiv n).symm.measurable
  have hcomp := hF.comp hborder
  have hg : Measurable (fun B : HermitianMatrix n =>
      ∫⁻ az : ℝ × (Fin n → ℂ), F (hermitianBorder B az.1 az.2)) := hcomp.lintegral_prod_right'
  convert hg using 1
  funext B
  have hB : Measurable (fun az : ℝ × (Fin n → ℂ) => F (hermitianBorder B az.1 az.2)) :=
    hcomp.comp (measurable_const.prodMk measurable_id)
  exact (lintegral_prod (fun az : ℝ × (Fin n → ℂ) => F (hermitianBorder B az.1 az.2))
    hB.aemeasurable).symm

end CauchyMoments
end
