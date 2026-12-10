module
public import CauchyMoments.WeylConstants
public import CauchyMoments.WeylInterlacingIntegration
public import CauchyMoments.HermitianConjugation
public import CauchyMoments.HermitianBorderSpectralIntegration
public import CauchyMoments.HermitianClassObservables
import Mathlib.Tactic.NormNum

/-!
# Global Weyl integration for actual complex Hermitian entry volume

The proof recursively borders an actual Hermitian matrix. The lower-block
inner integral is measurable and conjugacy invariant, so induction applies
without a measurable choice of eigenvectors. Actual radial integration,
secular bijection and Jacobian, and unitary similarity give the fixed-diagonal
border formula. Tonelli and the proved interlacing Vandermonde integral yield
the ordered angular recurrence. The proved N! chamber decomposition then
supplies the labeled full-space formula.

No spectral measure formula, matrix probability normalization, or missing
Jacobian is assumed. Tests are arbitrary measurable nonnegative class
functions, so infinite integrals are covered as well.
-/

public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace CauchyMoments

theorem hermitianEntryMeasure_zero_univ : (hermitianEntryMeasure 0) Set.univ=1 := by
  rw [hermitianEntryMeasure,Measure.map_apply
    (hermitianCoordinateMeasurableEquiv 0).symm.measurable MeasurableSet.univ]
  simp only [Set.preimage_univ]
  have hd : (volume : Measure (Fin 0 → ℝ)) Set.univ=1 := by
    rw [Measure.volume_pi_eq_dirac]
    exact measure_univ
  have hu : (volume : Measure (HermitianUpperIndex 0 → ℝ×ℝ)) Set.univ=1 := by
    rw [Measure.volume_pi_eq_dirac]
    exact measure_univ
  change ((volume : Measure (Fin 0 → ℝ)).prod
    (volume : Measure (HermitianUpperIndex 0 → ℝ×ℝ))) Set.univ=1
  rw [←Set.univ_prod_univ,Measure.prod_prod,hd,hu,mul_one]

theorem lintegral_hermitianEntryMeasure_zero (F : HermitianMatrix 0 → ℝ≥0∞) :
    (∫⁻ H,F H ∂hermitianEntryMeasure 0)=
      ENNReal.ofReal (cauchyOrderedAngularConstant 0)*
        ∫⁻ x : Fin 0 → ℝ in ascendingChamber 0,
          ENNReal.ofReal ((eigenvalueVandermonde x)^2)*F (hermitianDiagonal x) := by
  have hF : F=(fun _ : HermitianMatrix 0 => F 0) := by
    funext H
    exact congrArg F (Subsingleton.elim _ _)
  have hC : ascendingChamber 0=Set.univ := by
    ext x
    simp only [ascendingChamber,Set.mem_ofPred_eq,Set.mem_univ,iff_true]
    intro i
    exact Fin.elim0 i
  have hD (x : Fin 0 → ℝ) : eigenvalueVandermonde x=1 := by simp [eigenvalueVandermonde]
  rw [hF,cauchyOrderedAngularConstant_zero,hC]
  simp only [ENNReal.ofReal_one,one_mul,Measure.restrict_univ]
  simp only [hD,one_pow,ENNReal.ofReal_one,one_mul]
  rw [lintegral_const,hermitianEntryMeasure_zero_univ,mul_one,lintegral_const]
  rw [Measure.volume_pi_eq_dirac]
  simp only [measure_univ,mul_one]

/-- Global Weyl integration in an increasing chamber, for the actual
entry-coordinate Hermitian measure. -/
theorem lintegral_hermitianEntryMeasure_eq_ordered_spectral (N : ℕ)
    (F : HermitianMatrix N → ℝ≥0∞) (hF : Measurable F) (hclass : HermitianClassFunction F) :
    (∫⁻ H,F H ∂hermitianEntryMeasure N)=
      ENNReal.ofReal (cauchyOrderedAngularConstant N)*
        ∫⁻ x : Fin N → ℝ in ascendingChamber N,
          ENNReal.ofReal ((eigenvalueVandermonde x)^2)*F (hermitianDiagonal x) := by
  induction N with
  | zero => exact lintegral_hermitianEntryMeasure_zero F
  | succ n ih =>
    have hdiag : Measurable (fun lam : Fin (n+1) → ℝ => F (hermitianDiagonal lam)) :=
      hF.comp (measurable_hermitianDiagonal (n+1))
    have hborder := measurable_hermitianBorderIntegral F hF
    have hborderclass := hclass.hermitianBorderIntegral
    calc
      _ = ∫⁻ B,hermitianBorderIntegral F B ∂hermitianEntryMeasure n :=
        lintegral_hermitianEntryMeasure_border_fubini n F hF
      _ = ENNReal.ofReal (cauchyOrderedAngularConstant n)*
          ∫⁻ x : Fin n → ℝ in ascendingChamber n,
            ENNReal.ofReal ((eigenvalueVandermonde x)^2)*
              hermitianBorderIntegral F (hermitianDiagonal x) :=
        ih (hermitianBorderIntegral F) hborder hborderclass
      _ = ENNReal.ofReal (cauchyOrderedAngularConstant n)*
          ∫⁻ x : Fin n → ℝ in ascendingChamber n,
            (ENNReal.ofReal Real.pi)^n*
              ∫⁻ lam in {lam : Fin (n+1) → ℝ | x ∈ interlacingBox lam},
                ENNReal.ofReal (eigenvalueVandermonde x)*
                  (ENNReal.ofReal (eigenvalueVandermonde lam)*F (hermitianDiagonal lam)) := by
        congr 1
        apply setLIntegral_congr_fun (measurableSet_ascendingChamber n)
        intro x hx
        exact weighted_hermitianBorderIntegral_diagonal_eq_spectral F hF hclass x hx
      _ = ENNReal.ofReal (cauchyOrderedAngularConstant n)*
          ((ENNReal.ofReal Real.pi)^n*
            ∫⁻ x : Fin n → ℝ in ascendingChamber n,
              ∫⁻ lam in {lam : Fin (n+1) → ℝ | x ∈ interlacingBox lam},
                ENNReal.ofReal (eigenvalueVandermonde x)*
                  (ENNReal.ofReal (eigenvalueVandermonde lam)*F (hermitianDiagonal lam))) := by
        rw [lintegral_const_mul' _ _ (by finiteness)]
      _ = ENNReal.ofReal (cauchyOrderedAngularConstant n)*
          ((ENNReal.ofReal Real.pi)^n*
            (ENNReal.ofReal (1/(n.factorial:ℝ))*
              ∫⁻ lam in ascendingChamber (n+1),
                ENNReal.ofReal ((eigenvalueVandermonde lam)^2)*F (hermitianDiagonal lam))) := by
        rw [lintegral_ascending_interlacing_vandermonde_kernel n _ hdiag]
      _ = _ := by
        rw [cauchyOrderedAngularConstant_succ,
          ENNReal.ofReal_mul (mul_nonneg (cauchyOrderedAngularConstant_pos n).le
            (pow_nonneg Real.pi_pos.le n)),
          ENNReal.ofReal_mul (cauchyOrderedAngularConstant_pos n).le,
          ENNReal.ofReal_pow Real.pi_pos.le]
        ac_rfl

/-- Global entry-volume Weyl integration over labeled real coordinates.
The class-function hypothesis supplies diagonal permutation symmetry; the
N! chamber multiplicity and angular constant are proved internally. -/
theorem lintegral_hermitianEntryMeasure_eq_spectral (N : ℕ)
    (F : HermitianMatrix N → ℝ≥0∞) (hF : Measurable F) (hclass : HermitianClassFunction F) :
    (∫⁻ H,F H ∂hermitianEntryMeasure N)=
      ENNReal.ofReal (cauchyWeylAngularConstant N)*
        ∫⁻ x : Fin N → ℝ,
          ENNReal.ofReal ((eigenvalueVandermonde x)^2)*F (hermitianDiagonal x) := by
  rw [lintegral_hermitianEntryMeasure_eq_ordered_spectral N F hF hclass,
    lintegral_vandermonde_sq_symmetric_eq_factorial_mul_ascendingChamber
      (fun x => F (hermitianDiagonal x))
      (fun sigma x => hclass.diagonal_permutation x sigma),
    cauchyOrderedAngularConstant_eq_factorial_mul_labeled,
    ENNReal.ofReal_mul (cauchyWeylAngularConstant_pos N).le]
  simp only [ENNReal.ofReal_natCast,mul_assoc]

end CauchyMoments
end
