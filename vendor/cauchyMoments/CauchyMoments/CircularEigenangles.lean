module
public import CauchyMoments.CayleyConjugation
public import CauchyMoments.CayleyAngles
public import CauchyMoments.HermitianMatrixMoment
import Mathlib.Tactic.Ring

/-! Actual principal eigenangles and spectral identification of the source circular observable. -/

public section
noncomputable section
open Matrix
namespace CauchyMoments

theorem hermitianCayleyMatrix_diagonal {N : ℕ} (lam : Fin N → ℝ) :
    hermitianCayleyMatrix (hermitianDiagonal lam)=Matrix.diagonal (fun i => scalarCayley (lam i)) := by
  have hden : Complex.I • (1:Matrix (Fin N) (Fin N) ℂ)+(hermitianDiagonal lam:Matrix (Fin N) (Fin N) ℂ)=
      Matrix.diagonal (fun i => Complex.I+(lam i:ℂ)) := by
    ext i j
    by_cases hij : i=j <;> simp [hermitianDiagonal,Matrix.smul_apply,hij]
  have hnum : Complex.I • (1:Matrix (Fin N) (Fin N) ℂ)-(hermitianDiagonal lam:Matrix (Fin N) (Fin N) ℂ)=
      Matrix.diagonal (fun i => Complex.I-(lam i:ℂ)) := by
    ext i j
    by_cases hij : i=j <;> simp [hermitianDiagonal,Matrix.smul_apply,hij]
  have hinv : (Matrix.diagonal (fun i => Complex.I+(lam i:ℂ)))⁻¹=
      Matrix.diagonal (fun i => (Complex.I+(lam i:ℂ))⁻¹) := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.diagonal_mul_diagonal]
    apply Matrix.diagonal_eq_one.mpr
    funext i
    exact inv_mul_cancel₀ (scalarCayley_denominator_ne_zero (lam i))
  rw [hermitianCayleyMatrix,hden,hnum,hinv,Matrix.diagonal_mul_diagonal]
  congr 1

/-- Principal eigenangles derived from the actual inverse Cayley matrix. -/
@[expose] def circularEigenangles {N : ℕ} (U : CayleyUnitaryChart N) : Fin N → ℝ :=
  fun i => 2*Real.arctan ((unitaryInverseCayley U).isHermitian.eigenvalues i)

theorem circularEigenangles_mem_Ioo {N : ℕ} (U : CayleyUnitaryChart N) (i : Fin N) :
    -Real.pi<circularEigenangles U i ∧ circularEigenangles U i<Real.pi :=
  cayleyAngle_mem_Ioo _

theorem circularEigenangles_spectral {N : ℕ} (U : CayleyUnitaryChart N) :
    (U.val:Matrix (Fin N) (Fin N) ℂ)=
      Unitary.conjStarAlgAut ℂ _ (unitaryInverseCayley U).isHermitian.eigenvectorUnitary
        (Matrix.diagonal (fun i => Complex.exp ((circularEigenangles U i:ℂ)*Complex.I))) := by
  have he := congrArg (fun V : CayleyUnitaryChart N => (V.val:Matrix (Fin N) (Fin N) ℂ))
    (hermitianCayleyChart_unitaryInverseCayley U)
  calc
    _ = hermitianCayleyMatrix (unitaryInverseCayley U) := he.symm
    _ = _ := by
      rw [hermitianCayleyMatrix_eq_cfc,hermitianComplexCFC_spectral]
      congr 1
      apply congrArg Matrix.diagonal
      funext i
      exact scalarCayley_eq_exp_arctan _

/-- Literal source equation (39) observable on the genuine full-mass chart. -/
@[expose] def circularMomentObservable {N : ℕ} (k : ℂ) (U : CayleyUnitaryChart N) : ℂ :=
  ∑ i : Fin N, ((|Real.tan (circularEigenangles U i/2)|:ℝ):ℂ)^(2*k)*
    (((Real.cos (circularEigenangles U i/2)^2)⁻¹:ℝ):ℂ)

theorem circularMomentObservable_eq_trace_inverse {N : ℕ} (k : ℂ) (hk : -1/2<k.re)
    (U : CayleyUnitaryChart N) :
    circularMomentObservable k U=Matrix.trace (hermitianMomentObservable
      (unitaryInverseCayley U:Matrix (Fin N) (Fin N) ℂ) (unitaryInverseCayley U).isHermitian k) := by
  rw [circularMomentObservable,trace_hermitianMomentObservable]
  apply Finset.sum_congr rfl
  intro i _
  exact (cayleyAngle_source_observable _ k hk).symm

theorem circularMomentObservable_cayley {N : ℕ} (k : ℂ) (hk : -1/2<k.re)
    (H : HermitianMatrix N) :
    circularMomentObservable k (hermitianCayleyChart H)=
      Matrix.trace (hermitianMomentObservable (H:Matrix (Fin N) (Fin N) ℂ) H.isHermitian k) := by
  rw [circularMomentObservable_eq_trace_inverse k hk,unitaryInverseCayley_hermitianCayleyChart]

/-- Any actual principal-angle diagonalization gives the same source sum;
the observable is independent of a choice or order of eigenangles. -/
theorem circularMomentObservable_eq_of_diagonalization {N : ℕ} (k : ℂ) (hk : -1/2<k.re)
    (U : CayleyUnitaryChart N) (Q : Matrix.unitaryGroup (Fin N) ℂ) (theta : Fin N → ℝ)
    (htheta : ∀ i,-Real.pi<theta i ∧ theta i<Real.pi)
    (hdiag : (U.val:Matrix (Fin N) (Fin N) ℂ)=Unitary.conjStarAlgAut ℂ _ Q
      (Matrix.diagonal (fun i => Complex.exp ((theta i:ℂ)*Complex.I)))) :
    circularMomentObservable k U=
      ∑ i : Fin N, ((|Real.tan (theta i/2)|:ℝ):ℂ)^(2*k)*(((Real.cos (theta i/2)^2)⁻¹:ℝ):ℂ) := by
  let H := hermitianConjugate Q (hermitianDiagonal (fun i => Real.tan (theta i/2)))
  have he : hermitianCayley H=U.val := by
    apply Subtype.ext
    change hermitianCayleyMatrix H=(U.val:Matrix (Fin N) (Fin N) ℂ)
    rw [hermitianCayleyMatrix_conjugate,hermitianCayleyMatrix_diagonal,hdiag]
    congr 1
    apply congrArg Matrix.diagonal
    funext i
    exact scalarCayley_tan_half_principal (theta i) (htheta i)
  have hInv : unitaryInverseCayley U=H := by
    apply hermitianCayley_injective N
    have hcan := congrArg (fun V : CayleyUnitaryChart N => V.val) (hermitianCayleyChart_unitaryInverseCayley U)
    exact hcan.trans he.symm
  rw [circularMomentObservable_eq_trace_inverse k hk,hInv]
  change Matrix.trace (hermitianMomentObservable (hermitianConjugate Q
    (hermitianDiagonal (fun i => Real.tan (theta i/2))):Matrix (Fin N) (Fin N) ℂ) _ k)=_
  have hclass : Matrix.trace (hermitianMomentObservable (hermitianConjugate Q
      (hermitianDiagonal (fun i => Real.tan (theta i/2))):Matrix (Fin N) (Fin N) ℂ) _ k)=
      Matrix.trace (hermitianMomentObservable (hermitianDiagonal (fun i => Real.tan (theta i/2)):
        Matrix (Fin N) (Fin N) ℂ) _ k) :=
    hermitianClassFunction_trace_hermitianMomentObservable N k Q _
  rw [hclass,trace_hermitianMomentObservable_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  exact principalAngle_source_observable (theta i) (htheta i) k hk

end CauchyMoments
end
