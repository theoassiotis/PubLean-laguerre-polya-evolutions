module
public import CauchyMoments.CayleyConjugation
public import CauchyMoments.CayleyPhase
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Actual unitary diagonalization from the Cayley chart

A scalar unitary rotation avoiding the finite actual spectrum puts any
unitary matrix in the proved Cayley chart. The actual inverse Cayley map
and Hermitian functional calculus then produce its unitary diagonalization.
Scalar phase square roots, permutation matrices, and the actual diagonal
torus homomorphism support generation by coordinate phases. Finite products
are taken in the commutative torus, without assuming the unitary group is
commutative.
-/

public section
noncomputable section
open Matrix
namespace CauchyMoments

@[expose] def scalarUnitaryOfNormSq (z : ℂ) (hz : Complex.normSq z=1) : unitary ℂ :=
  ⟨z,by
    constructor
    · change (starRingEnd ℂ) z*z=1
      rw [←Complex.normSq_eq_conj_mul_self,hz]
      rfl
    · change z*(starRingEnd ℂ) z=1
      rw [Complex.mul_conj,hz]
      rfl⟩

@[expose] def diagonalUnitaryHom (N : ℕ) : (Fin N → unitary ℂ) →* Matrix.unitaryGroup (Fin N) ℂ where
  toFun f := ⟨Matrix.diagonal (fun i => (f i:ℂ)),by
    rw [Matrix.diagonal_mem_unitary,Pi.mem_unitary_iff]
    exact fun i => (f i).property⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' f g := by apply Subtype.ext; exact (Matrix.diagonal_mul_diagonal _ _).symm

@[expose] def coordinateUnitary {N : ℕ} (j : Fin N) (u : unitary ℂ) : Matrix.unitaryGroup (Fin N) ℂ :=
  diagonalUnitaryHom N (Pi.mulSingle j u)

theorem exists_phaseScalar_sq (u : unitary ℂ) :
    ∃ c t : ℝ,c^2+t^2=1 ∧ phaseScalar c t^2=(u:ℂ) := by
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (u:ℂ) (n := 2) (by norm_num)
  have hn : Complex.normSq v=1 := by
    have he := congrArg norm hv
    rw [norm_pow,CStarRing.norm_coe_unitary] at he
    rw [Complex.normSq_eq_norm_sq]
    nlinarith only [he,norm_nonneg v]
  refine ⟨v.re,v.im,?_,?_⟩
  · simpa only [Complex.normSq_apply,pow_two] using hn
  · have he : phaseScalar v.re v.im=v := by
      rw [phaseScalar,mul_comm Complex.I,Complex.re_add_im]
    rw [he,hv]

theorem coordinateUnitary_zero_eq_phase (n : ℕ) (u : unitary ℂ)
    (c t : ℝ) (hc : c^2+t^2=1) (hu : phaseScalar c t^2=(u:ℂ)) :
    coordinateUnitary (0:Fin (n+1)) u=phaseUnitary n c t hc := by
  apply Subtype.ext
  change Matrix.diagonal (fun i => (((Pi.mulSingle (0:Fin (n+1)) u : Fin (n+1) → unitary ℂ) i):ℂ))=
    Matrix.diagonal (Fin.cons (phaseScalar c t^2) (fun _ => 1))
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using hu.symm
  · simp [Pi.mulSingle,Fin.succ_ne_zero]

@[expose] def permutationUnitary {N : ℕ} (sigma : Equiv.Perm (Fin N)) : Matrix.unitaryGroup (Fin N) ℂ :=
  ⟨(1:Matrix (Fin N) (Fin N) ℂ).submatrix sigma (Equiv.refl _),by
    rw [Matrix.submatrix_equiv_mem_unitary]
    exact (unitary _).one_mem⟩

theorem permutationUnitary_conj_matrix {N : ℕ} (sigma : Equiv.Perm (Fin N))
    (M : Matrix (Fin N) (Fin N) ℂ) :
    (permutationUnitary sigma:Matrix (Fin N) (Fin N) ℂ)*M*
      star (permutationUnitary sigma:Matrix (Fin N) (Fin N) ℂ)=M.submatrix sigma sigma := by
  change ((1:Matrix (Fin N) (Fin N) ℂ).submatrix sigma (Equiv.refl _))*M*
    star ((1:Matrix (Fin N) (Fin N) ℂ).submatrix sigma (Equiv.refl _))=_
  simp only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_submatrix,Matrix.conjTranspose_one]
  rw [Matrix.one_submatrix_mul,Matrix.mul_submatrix_one]
  rfl

theorem permutationUnitary_conj_coordinate {N : ℕ} (sigma : Equiv.Perm (Fin N))
    (j : Fin N) (u : unitary ℂ) :
    permutationUnitary sigma*coordinateUnitary j u*star (permutationUnitary sigma)=
      coordinateUnitary (sigma.symm j) u := by
  apply Subtype.ext
  change (permutationUnitary sigma:Matrix (Fin N) (Fin N) ℂ)*(coordinateUnitary j u:Matrix (Fin N) (Fin N) ℂ)*
    star (permutationUnitary sigma:Matrix (Fin N) (Fin N) ℂ)=_
  rw [permutationUnitary_conj_matrix]
  change (Matrix.diagonal (fun i => (((Pi.mulSingle j u : Fin N → unitary ℂ) i):ℂ))).submatrix sigma sigma=
    Matrix.diagonal (fun i => (((Pi.mulSingle (sigma.symm j) u : Fin N → unitary ℂ) i):ℂ))
  rw [Matrix.submatrix_diagonal_equiv]
  congr 1
  funext i
  simp only [Pi.mulSingle,Function.update_apply_equiv_apply,Function.comp_def,Pi.one_apply]
  have hone : (fun _ : Fin N => (1:unitary ℂ))=(1:Fin N → unitary ℂ) := by funext k; rfl
  rw [hone]

theorem diagonalUnitaryHom_mem_of_coordinate {N : ℕ} (S : Subgroup (Matrix.unitaryGroup (Fin N) ℂ))
    (hS : ∀ (j : Fin N) (u : unitary ℂ),coordinateUnitary j u∈S) (f : Fin N → unitary ℂ) :
    diagonalUnitaryHom N f∈S := by
  let T := S.comap (diagonalUnitaryHom N)
  have hsingle (j : Fin N) : Pi.mulSingle j (f j)∈T := hS j (f j)
  have hp := T.prod_mem (fun j (_hj : j∈Finset.univ) => hsingle j)
  change f∈T
  simpa only [Finset.univ_prod_mulSingle] using hp

/-- A scalar unitary rotation places any matrix inside the no-minus-one chart. -/
theorem exists_scalar_rotation_isUnit_one_add {N : ℕ} (V : Matrix (Fin N) (Fin N) ℂ) :
    ∃ u : unitary ℂ,IsUnit (1+(u:ℂ) • V) := by
  obtain ⟨r,⟨x,rfl⟩,hr⟩ :=
    (Set.infinite_range_of_injective scalarCayley_injective).exists_notMem_finite V.finite_spectrum
  let r : ℂ := scalarCayley x
  have hrn : r≠0 := by
    have hn : ‖r‖=1 := scalarCayley_norm x
    intro hz
    rw [hz,norm_zero] at hn
    norm_num at hn
  have hn : Complex.normSq (-r⁻¹)=1 := by
    rw [Complex.normSq_neg,Complex.normSq_inv,show Complex.normSq r=1 from scalarCayley_normSq x]
    norm_num
  refine ⟨scalarUnitaryOfNormSq (-r⁻¹) hn,?_⟩
  have hi : IsUnit (r • (1:Matrix (Fin N) (Fin N) ℂ)-V) := by
    simpa only [Algebra.algebraMap_eq_smul_one] using spectrum.notMem_iff.mp hr
  let q : ℂˣ := Units.mk0 r⁻¹ (inv_ne_zero hrn)
  have hq : IsUnit (q • (r • (1:Matrix (Fin N) (Fin N) ℂ)-V)) := hi.smul q
  have he : q • (r • (1:Matrix (Fin N) (Fin N) ℂ)-V)=1+(-r⁻¹) • V := by
    change r⁻¹ • (r • (1:Matrix (Fin N) (Fin N) ℂ)-V)=_
    rw [smul_sub,smul_smul,inv_mul_cancel₀ hrn,one_smul,neg_smul,sub_eq_add_neg]
  change IsUnit (1+(-r⁻¹) • V)
  rwa [he] at hq

theorem diagonalUnitaryHom_const_mul {N : ℕ} (u : unitary ℂ) (V : Matrix (Fin N) (Fin N) ℂ) :
    (diagonalUnitaryHom N (fun _ => u):Matrix (Fin N) (Fin N) ℂ)*V=(u:ℂ) • V := by
  change Matrix.diagonal (fun _ : Fin N => (u:ℂ))*V=_
  have hd : Matrix.diagonal (fun _ : Fin N => (u:ℂ))=(u:ℂ) • (1:Matrix (Fin N) (Fin N) ℂ) := by
    ext i j
    by_cases hij : i=j <;> simp [Matrix.smul_apply,hij]
  rw [hd,smul_mul_assoc,one_mul]

/-- Every actual unitary matrix is unitarily conjugate to an actual diagonal
of scalar unitaries. The proof moves into the proved Cayley chart and uses
the Hermitian spectral theorem; no unitary spectral decomposition is assumed. -/
theorem exists_unitary_diagonalization {N : ℕ} (V : Matrix.unitaryGroup (Fin N) ℂ) :
    ∃ (Q : Matrix.unitaryGroup (Fin N) ℂ) (f : Fin N → unitary ℂ),
      V=Q*diagonalUnitaryHom N f*star Q := by
  obtain ⟨u,hu⟩ := exists_scalar_rotation_isUnit_one_add (V:Matrix (Fin N) (Fin N) ℂ)
  let W : Matrix.unitaryGroup (Fin N) ℂ := diagonalUnitaryHom N (fun _ => u)*V
  have hW : IsUnit (1+(W:Matrix (Fin N) (Fin N) ℂ)) := by
    change IsUnit (1+(diagonalUnitaryHom N (fun _ => u):Matrix (Fin N) (Fin N) ℂ)*(V:Matrix (Fin N) (Fin N) ℂ))
    rwa [diagonalUnitaryHom_const_mul]
  let C : CayleyUnitaryChart N := ⟨W,hW⟩
  let K : HermitianMatrix N := unitaryInverseCayley C
  let Q := K.isHermitian.eigenvectorUnitary
  let lam := K.isHermitian.eigenvalues
  let f : Fin N → unitary ℂ := fun i =>
    star u*scalarUnitaryOfNormSq (scalarCayley (lam i)) (scalarCayley_normSq (lam i))
  have hCK : hermitianCayley K=W :=
    congrArg (fun D : CayleyUnitaryChart N => D.val) (hermitianCayleyChart_unitaryInverseCayley C)
  have hs : (W:Matrix (Fin N) (Fin N) ℂ)=
      Unitary.conjStarAlgAut ℂ _ Q (Matrix.diagonal (fun i => scalarCayley (lam i))) := by
    rw [←hCK]
    change hermitianCayleyMatrix K=_
    rw [hermitianCayleyMatrix_eq_cfc,hermitianComplexCFC_spectral]
  have hVW : (V:Matrix (Fin N) (Fin N) ℂ)=(star u:ℂ) • (W:Matrix (Fin N) (Fin N) ℂ) := by
    change (V:Matrix (Fin N) (Fin N) ℂ)=(star u:ℂ) •
      ((diagonalUnitaryHom N (fun _ => u):Matrix (Fin N) (Fin N) ℂ)*(V:Matrix (Fin N) (Fin N) ℂ))
    rw [diagonalUnitaryHom_const_mul,smul_smul,u.property.1,one_smul]
  refine ⟨Q,f,?_⟩
  apply Subtype.ext
  change (V:Matrix (Fin N) (Fin N) ℂ)=
    Unitary.conjStarAlgAut ℂ _ Q (Matrix.diagonal (fun i => (f i:ℂ)))
  rw [hVW,hs,←map_smul]
  congr 1
  ext i j
  by_cases hij : i=j
  · subst j
    simp [Matrix.smul_apply,f,scalarUnitaryOfNormSq]
  · simp [Matrix.smul_apply,hij]

end CauchyMoments
end
