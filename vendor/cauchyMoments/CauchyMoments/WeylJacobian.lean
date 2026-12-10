module
public import CauchyMoments.HermitianCoordinates
public import CauchyMoments.CauchyEigenvalueEnsemble
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.Ring
/-!
# The local Hermitian spectral Jacobian

For a real diagonal matrix `D = diag(l)` and an off-diagonal skew-Hermitian
matrix `K(z)`, the actual matrix tangent is
`diag(a) + K(z) * D - D * K(z)`.
The entry-coordinate equivalence identifies this map with the identity on
diagonal coordinates and multiplication by `l j - l i` on both real
coordinates of each complex upper entry. Its real determinant is the square
of the source Vandermonde, including at repeated eigenvalues.

The final section proves the actual Frechet derivative at zero of
`exp(K(z)) * diag(l + a) * exp(-K(z))` in the ambient matrix space and proves
that this map is Hermitian-valued. This does not assert an injective spectral
chart, an angular measure formula, or global Weyl integration. Those remain
separate obligations recorded in `docs/WEYL_INTEGRATION_FRONTIER.md`.
-/

public section
noncomputable section
open Matrix
namespace CauchyMoments
@[expose] def weylStrictUpperMatrix {N : ℕ} (z : HermitianUpperIndex N→ℝ×ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => if h : i < j then Complex.mk (z ⟨(i,j),h⟩).1 (z ⟨(i,j),h⟩).2 else 0

@[expose] def weylSkewMatrix {N : ℕ} (z : HermitianUpperIndex N→ℝ×ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  weylStrictUpperMatrix z-(weylStrictUpperMatrix z).conjTranspose

theorem conjTranspose_weylSkewMatrix {N : ℕ} (z : HermitianUpperIndex N→ℝ×ℝ) :
    (weylSkewMatrix z).conjTranspose= -weylSkewMatrix z := by
  simp only [weylSkewMatrix, conjTranspose_sub, conjTranspose_conjTranspose]
  abel

theorem weylSkewMatrix_diag {N : ℕ} (z : HermitianUpperIndex N→ℝ×ℝ) (i : Fin N) :
    weylSkewMatrix z i i=0 := by
  simp [weylSkewMatrix, weylStrictUpperMatrix, conjTranspose_apply]

theorem weylSkewMatrix_upper {N : ℕ} (z : HermitianUpperIndex N→ℝ×ℝ) (ij : HermitianUpperIndex N) :
    weylSkewMatrix z ij.val.1 ij.val.2=Complex.mk (z ij).1 (z ij).2 := by
  have hnot : ¬ij.val.2 < ij.val.1 := not_lt_of_gt ij.property
  simp [weylSkewMatrix, weylStrictUpperMatrix, conjTranspose_apply, ij.property, hnot]

@[expose] def weylRadialTangentMatrix {N : ℕ} (l : Fin N→ℝ) (v : HermitianCoordinates N) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun i => (v.1 i:ℂ)) +
    weylSkewMatrix v.2*Matrix.diagonal (fun i => (l i:ℂ))-
    Matrix.diagonal (fun i => (l i:ℂ))*weylSkewMatrix v.2

theorem weylRadialTangentMatrix_diag {N : ℕ} (l : Fin N→ℝ) (v : HermitianCoordinates N) (i : Fin N) :
    weylRadialTangentMatrix l v i i=(v.1 i:ℂ) := by
  simp [weylRadialTangentMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul, weylSkewMatrix_diag]

theorem weylRadialTangentMatrix_upper {N : ℕ} (l : Fin N→ℝ) (v : HermitianCoordinates N) (ij : HermitianUpperIndex N) :
    weylRadialTangentMatrix l v ij.val.1 ij.val.2 =
      ((l ij.val.2-l ij.val.1:ℝ):ℂ)*Complex.mk (v.2 ij).1 (v.2 ij).2 := by
  have hne : ij.val.1≠ij.val.2 := ne_of_lt ij.property
  simp only [weylRadialTangentMatrix, Matrix.sub_apply, Matrix.add_apply,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_apply_ne _ hne,
    weylSkewMatrix_upper, Complex.ofReal_sub]
  ring

theorem isHermitian_weylRadialTangentMatrix {N : ℕ} (l : Fin N→ℝ) (v : HermitianCoordinates N) :
    (weylRadialTangentMatrix l v).IsHermitian := by
  have hd (a : Fin N→ℝ) : (Matrix.diagonal (fun i => (a i:ℂ))).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    by_cases h : i=j
    · subst j
      simp
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h)]
  change (weylRadialTangentMatrix l v).conjTranspose = weylRadialTangentMatrix l v
  simp only [weylRadialTangentMatrix, conjTranspose_sub, conjTranspose_add,
    conjTranspose_mul, (hd l).eq, (hd v.1).eq, conjTranspose_weylSkewMatrix,
    neg_mul, mul_neg]
  abel

@[expose] def weylRadialTangent {N : ℕ} (l : Fin N→ℝ) (v : HermitianCoordinates N) : HermitianMatrix N :=
  ⟨weylRadialTangentMatrix l v,(isHermitian_weylRadialTangentMatrix l v).isSelfAdjoint⟩

@[expose] def weylRadialTangentCoordinates {N : ℕ} (l : Fin N→ℝ) :
    HermitianCoordinates N→ₗ[ℝ] HermitianCoordinates N :=
  LinearMap.prodMap LinearMap.id (LinearMap.pi (fun ij : HermitianUpperIndex N =>
    ((l ij.val.2-l ij.val.1) • (LinearMap.id : (ℝ×ℝ)→ₗ[ℝ] (ℝ×ℝ))).comp (LinearMap.proj ij)))

theorem weylRadialTangentCoordinates_apply {N : ℕ} (l : Fin N→ℝ) (v : HermitianCoordinates N) :
    weylRadialTangentCoordinates l v =
      (v.1,fun ij => ((l ij.val.2-l ij.val.1)* (v.2 ij).1,
        (l ij.val.2-l ij.val.1)* (v.2 ij).2)) := by
  rfl

theorem coordinates_weylRadialTangent {N : ℕ} (l : Fin N→ℝ) (v : HermitianCoordinates N) :
    hermitianCoordinateEquiv N (weylRadialTangent l v)=weylRadialTangentCoordinates l v := by
  rw [weylRadialTangentCoordinates_apply]
  apply Prod.ext
  · funext i
    change (weylRadialTangentMatrix l v i i).re=v.1 i
    rw [weylRadialTangentMatrix_diag, Complex.ofReal_re]
  · funext ij
    change ((weylRadialTangentMatrix l v ij.val.1 ij.val.2).re,
      (weylRadialTangentMatrix l v ij.val.1 ij.val.2).im) = _
    rw [weylRadialTangentMatrix_upper]
    simp

theorem weylRadialTangentCoordinates_matrix {N : ℕ} (l : Fin N→ℝ) (v : HermitianCoordinates N) :
    ((hermitianCoordinateEquiv N).symm (weylRadialTangentCoordinates l v) :
      Matrix (Fin N) (Fin N) ℂ) =
      Matrix.diagonal (fun i => (v.1 i:ℂ))+weylSkewMatrix v.2*Matrix.diagonal (fun i => (l i:ℂ))-
        Matrix.diagonal (fun i => (l i:ℂ))*weylSkewMatrix v.2 := by
  rw [←coordinates_weylRadialTangent, LinearEquiv.symm_apply_apply]
  rfl

theorem prod_weylUpper_gaps {N : ℕ} (l : Fin N→ℝ) :
    (∏ ij : HermitianUpperIndex N, (l ij.val.2-l ij.val.1))=eigenvalueVandermonde l := by
  rw [←Finset.prod_subtype (Finset.univ.filter (fun ij : Fin N×Fin N => ij.1 < ij.2))
    (by simp) (fun ij : Fin N×Fin N => l ij.2-l ij.1), Finset.prod_filter]
  rw [Fintype.prod_prod_type]
  unfold eigenvalueVandermonde
  apply Finset.prod_congr rfl
  intro i _
  symm
  have hi : Finset.Ioi i=Finset.univ.filter (fun j : Fin N => i < j) := by
    ext j
    simp
  rw [hi]
  exact Finset.prod_filter (fun j : Fin N => i < j) (fun j => l j-l i)

theorem det_weylRadialTangentCoordinates {N : ℕ} (l : Fin N→ℝ) :
    LinearMap.det (weylRadialTangentCoordinates l)=(eigenvalueVandermonde l)^2 := by
  rw [weylRadialTangentCoordinates, LinearMap.det_prodMap, LinearMap.det_id, one_mul,
    LinearMap.det_pi]
  simp only [LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_prod,
    Module.finrank_self, Nat.reduceAdd]
  rw [Finset.prod_pow, prod_weylUpper_gaps]

@[expose] def weylStrictUpperLinearMap (N : ℕ) :
    (HermitianUpperIndex N→ℝ×ℝ)→ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ where
  toFun := weylStrictUpperMatrix
  map_add' z w := by
    ext i j
    by_cases h : i < j
    · simp only [weylStrictUpperMatrix, dite_eq_left h, Pi.add_apply, Prod.fst_add, Prod.snd_add,
        Matrix.add_apply]
      rfl
    · simp only [weylStrictUpperMatrix, dite_eq_right h, Matrix.add_apply, add_zero]
  map_smul' r z := by
    ext i j
    by_cases h : i < j
    · simp only [weylStrictUpperMatrix, dite_eq_left h, Pi.smul_apply, Matrix.smul_apply]
      apply Complex.ext <;> simp
    · simp only [weylStrictUpperMatrix, dite_eq_right h, Matrix.smul_apply, smul_zero]

@[expose] def weylSkewLinearMap (N : ℕ) :
    (HermitianUpperIndex N→ℝ×ℝ)→ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ where
  toFun := weylSkewMatrix
  map_add' z w := by
    have hu := (weylStrictUpperLinearMap N).map_add z w
    change weylStrictUpperMatrix (z+w)=weylStrictUpperMatrix z+weylStrictUpperMatrix w at hu
    simp only [weylSkewMatrix, hu, conjTranspose_add]
    abel
  map_smul' r z := by
    have hu := (weylStrictUpperLinearMap N).map_smul r z
    change weylStrictUpperMatrix (r • z)=r • weylStrictUpperMatrix z at hu
    simp only [weylSkewMatrix, hu, conjTranspose_smul, star_trivial, smul_sub, RingHom.id_apply]

@[expose] def weylDiagonalLinearMap (N : ℕ) :
    (Fin N→ℝ)→ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ where
  toFun := fun a => Matrix.diagonal (fun i => (a i:ℂ))
  map_add' a b := by
    simp only [Pi.add_apply, Complex.ofReal_add, diagonal_add]
  map_smul' r a := by
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    rw [←diagonal_smul]
    rfl

@[expose] def weylCommutatorCLM {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (D : A) : A→L[ℝ] A :=
  (ContinuousLinearMap.mul ℝ A).flip D-(ContinuousLinearMap.mul ℝ A) D

theorem hasFDerivAt_exp_conjugate_zero {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (D : A) :
    HasFDerivAt (fun k : A => NormedSpace.exp k*D*NormedSpace.exp (-k)) (weylCommutatorCLM D) 0 := by
  have he : HasFDerivAt (fun k : A => NormedSpace.exp k) (1 : A→L[ℝ] A) 0 := hasFDerivAt_exp_zero
  have hn : HasFDerivAt (fun k : A => NormedSpace.exp (-k)) (-1 : A→L[ℝ] A) 0 := by
    have hneg := (- (1 : A→L[ℝ] A)).hasFDerivAt (x := (0:A))
    have he' : HasFDerivAt (fun k : A => NormedSpace.exp k) (1 : A→L[ℝ] A)
        ((- (1 : A→L[ℝ] A)) 0) := by simpa using he
    convert! he'.comp 0 hneg using 1
  have h := (he.mul_const' D).mul' hn
  convert! h using 1
  ext x
  simp [weylCommutatorCLM, NormedSpace.exp_zero, sub_eq_add_neg, add_comm]

@[expose] def weylExpConjugationDerivative {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (D : A) : (A×A)→L[ℝ] A :=
  (weylCommutatorCLM D).comp (ContinuousLinearMap.fst ℝ A A)+ContinuousLinearMap.snd ℝ A A

theorem hasFDerivAt_exp_conjugation_with_diagonal_zero {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (D : A) :
    HasFDerivAt (fun v : A×A => NormedSpace.exp v.1*(D+v.2)*NormedSpace.exp (-v.1))
      (weylExpConjugationDerivative D) (0,0) := by
  let fst := ContinuousLinearMap.fst ℝ A A
  let snd := ContinuousLinearMap.snd ℝ A A
  have he : HasFDerivAt (fun k : A => NormedSpace.exp k) (1 : A→L[ℝ] A) 0 := hasFDerivAt_exp_zero
  have he' : HasFDerivAt (fun k : A => NormedSpace.exp k) (1 : A→L[ℝ] A) (fst (0,0)) := by
    change HasFDerivAt _ _ (0:A)
    exact he
  have hf : HasFDerivAt (fun v : A×A => NormedSpace.exp v.1) fst (0,0) := by
    convert! he'.comp (0,0) (fst.hasFDerivAt (x := (0,0))) using 1
  have hneg : HasFDerivAt (fun v : A×A => -v.1) (-fst) (0,0) := by
    exact (fst.hasFDerivAt (x := (0,0))).neg
  have heNeg : HasFDerivAt (fun k : A => NormedSpace.exp k) (1 : A→L[ℝ] A) ((fun v : A×A => -v.1) (0,0)) := by
    simpa only [neg_zero] using he
  have hnf : HasFDerivAt (fun v : A×A => NormedSpace.exp (-v.1)) (-fst) (0,0) := by
    convert! heNeg.comp (0,0) hneg using 1
  have hm : HasFDerivAt (fun v : A×A => D+v.2) snd (0,0) := by
    exact (snd.hasFDerivAt (x := (0,0))).const_add D
  have h := (hf.mul' hm).mul' hnf
  convert! h using 1
  ext v <;> simp [weylExpConjugationDerivative, weylCommutatorCLM, NormedSpace.exp_zero,
    fst, snd, sub_eq_add_neg, add_comm, add_assoc]


open scoped Matrix.Norms.Operator

@[expose] def weylSpectralEmbedding (N : ℕ) :
    HermitianCoordinates N→L[ℝ] (Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ) :=
  (((weylSkewLinearMap N).comp (LinearMap.snd ℝ _ _)).prod
    ((weylDiagonalLinearMap N).comp (LinearMap.fst ℝ _ _))).toContinuousLinearMap

theorem weylSpectralEmbedding_apply {N : ℕ} (v : HermitianCoordinates N) :
    weylSpectralEmbedding N v=(weylSkewMatrix v.2,Matrix.diagonal (fun i => (v.1 i:ℂ))) := by
  rfl

@[expose] def weylSpectralExponentialMap {N : ℕ} (l : Fin N→ℝ) (v : HermitianCoordinates N) :
    Matrix (Fin N) (Fin N) ℂ :=
  NormedSpace.exp (weylSkewMatrix v.2)*Matrix.diagonal (fun i => ((l i+v.1 i:ℝ):ℂ))*
    NormedSpace.exp (-weylSkewMatrix v.2)

@[expose] def weylRadialTangentCLM {N : ℕ} (l : Fin N→ℝ) :
    HermitianCoordinates N→L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  (weylExpConjugationDerivative (Matrix.diagonal (fun i => (l i:ℂ)))).comp (weylSpectralEmbedding N)

theorem weylRadialTangentCLM_apply {N : ℕ} (l : Fin N→ℝ) (v : HermitianCoordinates N) :
    weylRadialTangentCLM l v=weylRadialTangentMatrix l v := by
  change weylSkewMatrix v.2*Matrix.diagonal (fun i => (l i:ℂ))-
    Matrix.diagonal (fun i => (l i:ℂ))*weylSkewMatrix v.2+
    Matrix.diagonal (fun i => (v.1 i:ℂ))= _
  unfold weylRadialTangentMatrix
  abel

theorem hasFDerivAt_weylSpectralExponentialMap_zero {N : ℕ} (l : Fin N→ℝ) :
    HasFDerivAt (weylSpectralExponentialMap l) (weylRadialTangentCLM l) 0 := by
  let D := Matrix.diagonal (fun i => (l i:ℂ))
  have h := hasFDerivAt_exp_conjugation_with_diagonal_zero D
  have h' : HasFDerivAt (fun v => NormedSpace.exp v.1*(D+v.2)*NormedSpace.exp (-v.1))
      (weylExpConjugationDerivative D) (weylSpectralEmbedding N 0) := by
    convert! h using 1
    exact map_zero _
  have hc := h'.comp 0 ((weylSpectralEmbedding N).hasFDerivAt (x:=0))
  convert! hc using 1
  funext v
  simp only [Function.comp_apply]
  rw [weylSpectralEmbedding_apply]
  simp only [weylSpectralExponentialMap, Complex.ofReal_add, diagonal_add, D]

theorem isHermitian_weylSpectralExponentialMap {N : ℕ} (l : Fin N→ℝ) (v : HermitianCoordinates N) :
    (weylSpectralExponentialMap l v).IsHermitian := by
  have hk : star (weylSkewMatrix v.2) = -weylSkewMatrix v.2 := conjTranspose_weylSkewMatrix v.2
  have hd : IsSelfAdjoint (Matrix.diagonal (fun i => ((l i+v.1 i:ℝ):ℂ))) :=
    (hermitianDiagonal (fun i => l i+v.1 i)).property
  change star (weylSpectralExponentialMap l v)=weylSpectralExponentialMap l v
  simp only [weylSpectralExponentialMap, star_mul, NormedSpace.star_exp,
    star_neg, hk, neg_neg, hd.star_eq, mul_assoc]

end CauchyMoments
end
