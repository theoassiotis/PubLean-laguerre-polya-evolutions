/- Characteristic polynomial and unitary similarity for actual Hermitian borders. -/
module
public import CauchyMoments.HermitianSpectralFunctions
public import CauchyMoments.HermitianBorderCoordinates
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Hermitian borders, characteristic polynomials, and unitary similarity

Equal characteristic polynomials give unitary similarity of actual Hermitian
matrices, using Mathlib's sorted real eigenvalues and spectral theorem.
For the actual border of a real diagonal matrix, a Schur complement computes
the characteristic polynomial away from its finitely many poles; polynomial
identity then removes this restriction. Its coefficients use the actual
squared complex border norms.

The last theorem transfers a supplied literal factorization of this
characteristic polynomial into an actual unitary conjugacy to the real
diagonal matrix. It is algebraic infrastructure and assumes no Weyl formula
or probability pushforward.
-/

public section
noncomputable section
open Matrix Polynomial
namespace CauchyMoments

theorem unitary_similarity_of_isHermitian_charpoly_eq {N : ℕ}
    (A B : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hchar : A.charpoly=B.charpoly) :
    ∃ U : Matrix.unitaryGroup (Fin N) ℂ, A=Unitary.conjStarAlgAut ℂ _ U B := by
  have heig : hA.eigenvalues=hB.eigenvalues :=
    (hA.eigenvalues_eq_eigenvalues_iff hB).mpr hchar
  refine ⟨hA.eigenvectorUnitary*star hB.eigenvectorUnitary,?_⟩
  rw [Unitary.conjStarAlgAut_mul_apply,hB.conjStarAlgAut_star_eigenvectorUnitary,←heig]
  exact hA.spectral_theorem

theorem unitary_similarity_diagonal_of_isHermitian_charpoly {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian) (lam : Fin N → ℝ)
    (hchar : A.charpoly=∏ i : Fin N, (X-C (lam i:ℂ))) :
    ∃ U : Matrix.unitaryGroup (Fin N) ℂ,
      A=Unitary.conjStarAlgAut ℂ _ U (Matrix.diagonal (fun i => (lam i:ℂ))) := by
  apply unitary_similarity_of_isHermitian_charpoly_eq A _ hA
  · apply Matrix.isHermitian_diagonal_iff.mpr
    intro i
    exact Complex.conj_ofReal _
  · simpa only [Matrix.charpoly_diagonal] using hchar


private def borderIndexEquiv (n : ℕ) : Fin 1 ⊕ Fin n ≃ Fin (n+1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (Sum.inl 0) Sum.inr
  left_inv := by
    intro i
    cases i with
    | inl i => have hi : i=0 := Subsingleton.elim _ _; subst i; rfl
    | inr i => rfl
  right_inv := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i <;> rfl

private theorem scalar_sub_arrow_submatrix (n : ℕ) (x : Fin n → ℝ) (a : ℝ)
    (z : Fin n → ℂ) (t : ℂ) :
    (Matrix.scalar (Fin (n+1)) t-
      (hermitianBorder (hermitianDiagonal x) a z:Matrix (Fin (n+1)) (Fin (n+1)) ℂ)).submatrix
        (borderIndexEquiv n) (borderIndexEquiv n)=
      Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 => t-(a:ℂ))
        (Matrix.of fun (_ : Fin 1) j => -star (z j)) (Matrix.of fun i (_ : Fin 1) => -z i)
          (Matrix.diagonal (fun i => t-(x i:ℂ))) := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j => simp [borderIndexEquiv,Matrix.scalar_apply,Matrix.submatrix_apply,Matrix.fromBlocks,Matrix.diagonal]
    | inr j => simp [borderIndexEquiv,Matrix.scalar_apply,Matrix.submatrix_apply,Matrix.fromBlocks,Matrix.diagonal,eq_comm]
  | inr i =>
    cases j with
    | inl j => simp [borderIndexEquiv,Matrix.scalar_apply,Matrix.submatrix_apply,Matrix.fromBlocks,Matrix.diagonal]
    | inr j =>
      by_cases hij : i=j
      · subst j
        simp [borderIndexEquiv,Matrix.scalar_apply,Matrix.submatrix_apply,Matrix.fromBlocks,Matrix.diagonal,hermitianDiagonal]
      · simp [borderIndexEquiv,Matrix.scalar_apply,Matrix.submatrix_apply,Matrix.fromBlocks,Matrix.diagonal,hermitianDiagonal,hij]


private theorem hermitianArrow_eval_charpoly (n : ℕ) (x : Fin n → ℝ) (a : ℝ)
    (z : Fin n → ℂ) (t : ℂ) (hne : ∀ i, t-(x i:ℂ)≠0) :
    ((hermitianBorder (hermitianDiagonal x) a z:Matrix (Fin (n+1)) (Fin (n+1)) ℂ).charpoly).eval t =
      (t-(a:ℂ))*(∏ i : Fin n, (t-(x i:ℂ)))-
        ∑ i : Fin n, (Complex.normSq (z i):ℂ)*∏ k ∈ Finset.univ.erase i, (t-(x k:ℂ)) := by
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => t-(x i:ℂ))
  let _ : Invertible D := {
    invOf := Matrix.diagonal (fun i => (t-(x i:ℂ))⁻¹)
    invOf_mul_self := by
      change Matrix.diagonal (fun i => (t-(x i:ℂ))⁻¹)*
        Matrix.diagonal (fun i => t-(x i:ℂ))=1
      rw [Matrix.diagonal_mul_diagonal,←Matrix.diagonal_one]
      congr 1
      funext i
      exact inv_mul_cancel₀ (hne i)
    mul_invOf_self := by
      change Matrix.diagonal (fun i => t-(x i:ℂ))*
        Matrix.diagonal (fun i => (t-(x i:ℂ))⁻¹)=1
      rw [Matrix.diagonal_mul_diagonal,←Matrix.diagonal_one]
      congr 1
      funext i
      exact mul_inv_cancel₀ (hne i)
  }
  have hinv : ⅟D=Matrix.diagonal (fun i => (t-(x i:ℂ))⁻¹) := rfl
  have hs : ((hermitianBorder (hermitianDiagonal x) a z:Matrix (Fin (n+1)) (Fin (n+1)) ℂ).charpoly).eval t =
      (∏ i : Fin n, (t-(x i:ℂ)))*
        ((t-(a:ℂ))-∑ i : Fin n, star (z i)*(t-(x i:ℂ))⁻¹*z i) := by
    rw [Matrix.eval_charpoly,
      ←Matrix.det_submatrix_equiv_self (borderIndexEquiv n),scalar_sub_arrow_submatrix,
      ]
    change (Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 => t-(a:ℂ))
      (Matrix.of fun (_ : Fin 1) j => -star (z j)) (Matrix.of fun i (_ : Fin 1) => -z i) D).det = _
    rw [Matrix.det_fromBlocks₂₂]
    rw [show ⅟(Matrix.diagonal (fun i => t-(x i:ℂ)))=Matrix.diagonal (fun i => (t-(x i:ℂ))⁻¹) from hinv]
    simp [D,Matrix.mul_apply,Matrix.diagonal_apply]
  rw [hs,mul_sub,Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro i _
    have hp : (∏ k : Fin n, (t-(x k:ℂ)))=
        (t-(x i:ℂ))*(∏ k ∈ Finset.univ.erase i, (t-(x k:ℂ))) :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    rw [hp]
    calc
      _ = (star (z i)*z i)*(∏ k ∈ Finset.univ.erase i, (t-(x k:ℂ)))*
        ((t-(x i:ℂ))*(t-(x i:ℂ))⁻¹) := by ring
      _ = _ := by
        rw [mul_inv_cancel₀ (hne i),mul_one]
        congr 1
        exact Complex.normSq_eq_conj_mul_self.symm


@[expose] def hermitianArrowPolynomial {n : ℕ} (x : Fin n → ℝ) (a : ℝ) (z : Fin n → ℂ) : ℝ[X] :=
  (X-C a)*(∏ i : Fin n, (X-C (x i)))-
    ∑ i : Fin n, C (Complex.normSq (z i))*(∏ k ∈ Finset.univ.erase i, (X-C (x k)))

theorem charpoly_hermitianBorder_diagonal_complex {n : ℕ} (x : Fin n → ℝ) (a : ℝ)
    (z : Fin n → ℂ) :
    (hermitianBorder (hermitianDiagonal x) a z:Matrix (Fin (n+1)) (Fin (n+1)) ℂ).charpoly =
      (X-C (a:ℂ))*(∏ i : Fin n, (X-C (x i:ℂ)))-
        ∑ i : Fin n, C (Complex.normSq (z i):ℂ)*(∏ k ∈ Finset.univ.erase i, (X-C (x k:ℂ))) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.finite_range (fun i : Fin n => (x i:ℂ))).infinite_compl.mono
  intro t ht
  have hne : ∀ i, t-(x i:ℂ)≠0 := by
    intro i
    apply sub_ne_zero.mpr
    intro he
    exact ht ⟨i,he.symm⟩
  change ((hermitianBorder (hermitianDiagonal x) a z:Matrix (Fin (n+1)) (Fin (n+1)) ℂ).charpoly).eval t = _
  rw [hermitianArrow_eval_charpoly n x a z t hne]
  simp only [eval_sub,eval_mul,eval_prod,eval_finsetSum,eval_X,eval_C]

theorem charpoly_hermitianBorder_diagonal {n : ℕ} (x : Fin n → ℝ) (a : ℝ)
    (z : Fin n → ℂ) :
    (hermitianBorder (hermitianDiagonal x) a z:Matrix (Fin (n+1)) (Fin (n+1)) ℂ).charpoly =
      (hermitianArrowPolynomial x a z).map Complex.ofRealHom := by
  rw [charpoly_hermitianBorder_diagonal_complex]
  simp only [hermitianArrowPolynomial,Polynomial.map_sub,Polynomial.map_mul,
    Polynomial.map_prod,Polynomial.map_sum,Polynomial.map_X,Polynomial.map_C,Complex.ofRealHom_eq_coe]

theorem unitary_similarity_hermitianBorder_diagonal {n : ℕ} (x : Fin n → ℝ) (a : ℝ)
    (z : Fin n → ℂ) (lam : Fin (n+1) → ℝ)
    (hroots : hermitianArrowPolynomial x a z=∏ i : Fin (n+1), (X-C (lam i))) :
    ∃ U : Matrix.unitaryGroup (Fin (n+1)) ℂ,
      (hermitianBorder (hermitianDiagonal x) a z:Matrix (Fin (n+1)) (Fin (n+1)) ℂ)=
        Unitary.conjStarAlgAut ℂ _ U (Matrix.diagonal (fun i => (lam i:ℂ))) := by
  apply unitary_similarity_diagonal_of_isHermitian_charpoly _
    (HermitianMatrix.isHermitian (hermitianBorder (hermitianDiagonal x) a z)) lam
  rw [charpoly_hermitianBorder_diagonal,hroots]
  simp only [Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,Complex.ofRealHom_eq_coe]

end CauchyMoments
end
