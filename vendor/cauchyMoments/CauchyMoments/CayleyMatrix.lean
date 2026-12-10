module
public import CauchyMoments.CayleyScalar
public import CauchyMoments.HermitianComplexAlgebra
public import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# Actual matrix Cayley transform and its inverse chart

The literal source equation (3) is unitary and has invertible I+U. Its
actual rational inverse is Hermitian on that open chart, and both inverse
compositions are proved. No Haar or measure transport premise is used.
-/

public section
noncomputable section
open Matrix
namespace CauchyMoments

@[expose] def hermitianCayleyMatrix {N : ℕ} (H : HermitianMatrix N) : Matrix (Fin N) (Fin N) ℂ :=
  (Complex.I • 1-(H:Matrix (Fin N) (Fin N) ℂ))*
    (Complex.I • 1+(H:Matrix (Fin N) (Fin N) ℂ))⁻¹

theorem cayleyDenominator_eq_cfc {N : ℕ} (H : HermitianMatrix N) :
    Complex.I • (1:Matrix (Fin N) (Fin N) ℂ)+(H:Matrix (Fin N) (Fin N) ℂ)=
      hermitianComplexCFC (H:Matrix (Fin N) (Fin N) ℂ) H.isHermitian (fun x => Complex.I+(x:ℂ)) := by
  calc
    _ = hermitianComplexCFC _ H.isHermitian (fun _ => Complex.I)+
        hermitianComplexCFC _ H.isHermitian (fun x => (x:ℂ)) := by
      rw [hermitianComplexCFC_const,hermitianComplexCFC_id]
    _ = _ := hermitianComplexCFC_add _ H.isHermitian _ _

theorem cayleyNumerator_eq_cfc {N : ℕ} (H : HermitianMatrix N) :
    Complex.I • (1:Matrix (Fin N) (Fin N) ℂ)-(H:Matrix (Fin N) (Fin N) ℂ)=
      hermitianComplexCFC (H:Matrix (Fin N) (Fin N) ℂ) H.isHermitian (fun x => Complex.I-(x:ℂ)) := by
  calc
    _ = hermitianComplexCFC _ H.isHermitian (fun _ => Complex.I)-
        hermitianComplexCFC _ H.isHermitian (fun x => (x:ℂ)) := by
      rw [hermitianComplexCFC_const,hermitianComplexCFC_id]
    _ = _ := hermitianComplexCFC_sub _ H.isHermitian _ _

theorem isUnit_cayleyDenominator {N : ℕ} (H : HermitianMatrix N) :
    IsUnit (Complex.I • (1:Matrix (Fin N) (Fin N) ℂ)+(H:Matrix (Fin N) (Fin N) ℂ)) := by
  rw [cayleyDenominator_eq_cfc]
  exact isUnit_hermitianComplexCFC _ H.isHermitian _ scalarCayley_denominator_ne_zero

theorem hermitianCayleyMatrix_eq_cfc {N : ℕ} (H : HermitianMatrix N) :
    hermitianCayleyMatrix H=
      hermitianComplexCFC (H:Matrix (Fin N) (Fin N) ℂ) H.isHermitian scalarCayley := by
  rw [hermitianCayleyMatrix,cayleyNumerator_eq_cfc,cayleyDenominator_eq_cfc,
    hermitianComplexCFC_inv _ H.isHermitian _ scalarCayley_denominator_ne_zero,
    hermitianComplexCFC_mul]
  congr 1

theorem hermitianCayleyMatrix_mem_unitary {N : ℕ} (H : HermitianMatrix N) :
    hermitianCayleyMatrix H ∈ unitary (Matrix (Fin N) (Fin N) ℂ) := by
  rw [hermitianCayleyMatrix_eq_cfc]
  apply hermitianComplexCFC_unitary
  intro x
  change (starRingEnd ℂ) (scalarCayley x)*scalarCayley x=1
  rw [←Complex.normSq_eq_conj_mul_self,scalarCayley_normSq]
  rfl

@[expose] def hermitianCayley {N : ℕ} (H : HermitianMatrix N) : Matrix.unitaryGroup (Fin N) ℂ :=
  ⟨hermitianCayleyMatrix H,hermitianCayleyMatrix_mem_unitary H⟩

theorem one_add_hermitianCayley_eq_cfc {N : ℕ} (H : HermitianMatrix N) :
    1+(hermitianCayley H:Matrix (Fin N) (Fin N) ℂ)=
      hermitianComplexCFC (H:Matrix (Fin N) (Fin N) ℂ) H.isHermitian
        (fun x => 1+scalarCayley x) := by
  change 1+hermitianCayleyMatrix H=_
  rw [hermitianCayleyMatrix_eq_cfc]
  have he : (1:Matrix (Fin N) (Fin N) ℂ)=hermitianComplexCFC _ H.isHermitian (fun _ => 1) := by
    rw [hermitianComplexCFC_const,one_smul]
  rw [he,hermitianComplexCFC_add]

theorem isUnit_one_add_hermitianCayley {N : ℕ} (H : HermitianMatrix N) :
    IsUnit (1+(hermitianCayley H:Matrix (Fin N) (Fin N) ℂ)) := by
  rw [one_add_hermitianCayley_eq_cfc]
  exact isUnit_hermitianComplexCFC _ H.isHermitian _ one_add_scalarCayley_ne_zero

@[expose] def unitaryInverseCayleyMatrix {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Complex.I • ((1-(U:Matrix (Fin N) (Fin N) ℂ))*(1+(U:Matrix (Fin N) (Fin N) ℂ))⁻¹)

theorem unitaryInverseCayleyMatrix_hermitianCayley {N : ℕ} (H : HermitianMatrix N) :
    unitaryInverseCayleyMatrix (hermitianCayley H)=(H:Matrix (Fin N) (Fin N) ℂ) := by
  unfold unitaryInverseCayleyMatrix
  rw [one_add_hermitianCayley_eq_cfc,
    hermitianComplexCFC_inv _ H.isHermitian _ one_add_scalarCayley_ne_zero]
  have hn : 1-(hermitianCayley H:Matrix (Fin N) (Fin N) ℂ)=
      hermitianComplexCFC (H:Matrix (Fin N) (Fin N) ℂ) H.isHermitian
        (fun x => 1-scalarCayley x) := by
    change 1-hermitianCayleyMatrix H=_
    rw [hermitianCayleyMatrix_eq_cfc]
    have he : (1:Matrix (Fin N) (Fin N) ℂ)=hermitianComplexCFC _ H.isHermitian (fun _ => 1) := by
      rw [hermitianComplexCFC_const,one_smul]
    rw [he,hermitianComplexCFC_sub]
  rw [hn,hermitianComplexCFC_mul,hermitianComplexCFC_smul]
  have he : (fun x : ℝ => Complex.I*((1-scalarCayley x)*(1+scalarCayley x)⁻¹))=
      (fun x : ℝ => (x:ℂ)) := by
    funext x
    simpa only [div_eq_mul_inv,mul_assoc] using scalarCayley_inverse_identity x
  rw [he,hermitianComplexCFC_id]

theorem hermitianCayley_injective (N : ℕ) : Function.Injective (@hermitianCayley N) := by
  intro H K he
  apply Subtype.ext
  have hi := congrArg unitaryInverseCayleyMatrix he
  simpa only [unitaryInverseCayleyMatrix_hermitianCayley] using hi

theorem unitaryInverseCayleyMatrix_mul_one_add {N : ℕ}
    (U : Matrix.unitaryGroup (Fin N) ℂ) (hU : IsUnit (1+(U:Matrix (Fin N) (Fin N) ℂ))) :
    unitaryInverseCayleyMatrix U*(1+(U:Matrix (Fin N) (Fin N) ℂ))=
      Complex.I • (1-(U:Matrix (Fin N) (Fin N) ℂ)) := by
  rw [unitaryInverseCayleyMatrix,smul_mul_assoc,Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hU),mul_one]

theorem unitaryInverseCayleyMatrix_isHermitian {N : ℕ}
    (U : Matrix.unitaryGroup (Fin N) ℂ) (hU : IsUnit (1+(U:Matrix (Fin N) (Fin N) ℂ))) :
    (unitaryInverseCayleyMatrix U).IsHermitian := by
  apply IsSelfAdjoint.isHermitian
  apply hU.isSelfAdjoint_conjugate_iff'.mp
  rw [Matrix.mul_assoc,unitaryInverseCayleyMatrix_mul_one_add U hU,mul_smul_comm]
  have he : star (1+(U:Matrix (Fin N) (Fin N) ℂ))*(1-(U:Matrix (Fin N) (Fin N) ℂ))=
      star (U:Matrix (Fin N) (Fin N) ℂ)-(U:Matrix (Fin N) (Fin N) ℂ) := by
    simp only [star_add,star_one,add_mul,mul_sub,one_mul,mul_one,Unitary.coe_star_mul_self]
    noncomm_ring
  rw [he]
  change star (Complex.I • (star (U:Matrix (Fin N) (Fin N) ℂ)-(U:Matrix (Fin N) (Fin N) ℂ)))=_
  simp only [star_smul,star_sub,star_star,Complex.star_def,Complex.conj_I]
  module

abbrev CayleyUnitaryChart (N : ℕ) :=
  {U : Matrix.unitaryGroup (Fin N) ℂ // IsUnit (1+(U:Matrix (Fin N) (Fin N) ℂ))}

@[expose] def unitaryInverseCayley {N : ℕ} (U : CayleyUnitaryChart N) : HermitianMatrix N :=
  ⟨unitaryInverseCayleyMatrix U.val,(unitaryInverseCayleyMatrix_isHermitian U.val U.property).isSelfAdjoint⟩

@[expose] def hermitianCayleyChart {N : ℕ} (H : HermitianMatrix N) : CayleyUnitaryChart N :=
  ⟨hermitianCayley H,isUnit_one_add_hermitianCayley H⟩

theorem unitaryInverseCayley_hermitianCayleyChart {N : ℕ} (H : HermitianMatrix N) :
    unitaryInverseCayley (hermitianCayleyChart H)=H := by
  apply Subtype.ext
  exact unitaryInverseCayleyMatrix_hermitianCayley H

theorem hermitianCayleyChart_unitaryInverseCayley {N : ℕ} (U : CayleyUnitaryChart N) :
    hermitianCayleyChart (unitaryInverseCayley U)=U := by
  apply Subtype.ext
  apply Subtype.ext
  let V : Matrix (Fin N) (Fin N) ℂ := U.val
  let K : HermitianMatrix N := unitaryInverseCayley U
  have hKS : (K:Matrix (Fin N) (Fin N) ℂ)*(1+V)=Complex.I • (1-V) :=
    unitaryInverseCayleyMatrix_mul_one_add U.val U.property
  have hrel : (Complex.I • 1+(K:Matrix (Fin N) (Fin N) ℂ))*V=
      Complex.I • 1-(K:Matrix (Fin N) (Fin N) ℂ) := by
    rw [mul_add,mul_one] at hKS
    have hKV : (K:Matrix (Fin N) (Fin N) ℂ)*V=Complex.I • (1-V)-(K:Matrix (Fin N) (Fin N) ℂ) := by
      rw [←hKS]
      abel
    rw [add_mul,smul_mul_assoc,one_mul,hKV,smul_sub]
    abel
  have hc : (Complex.I • 1+(K:Matrix (Fin N) (Fin N) ℂ))*
      (Complex.I • 1-(K:Matrix (Fin N) (Fin N) ℂ))=
      (Complex.I • 1-(K:Matrix (Fin N) (Fin N) ℂ))*
      (Complex.I • 1+(K:Matrix (Fin N) (Fin N) ℂ)) := by
    simp only [add_mul,mul_sub,sub_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_add,smul_sub,mul_one,one_mul]
    module
  change hermitianCayleyMatrix K=V
  apply (isUnit_cayleyDenominator K).mul_right_inj.mp
  rw [hrel,hermitianCayleyMatrix,←Matrix.mul_assoc,hc,Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cayleyDenominator K)),mul_one]

@[expose] def cayleyEquiv (N : ℕ) : HermitianMatrix N ≃ CayleyUnitaryChart N where
  toFun := hermitianCayleyChart
  invFun := unitaryInverseCayley
  left_inv := unitaryInverseCayley_hermitianCayleyChart
  right_inv := hermitianCayleyChart_unitaryInverseCayley

end CauchyMoments
end
