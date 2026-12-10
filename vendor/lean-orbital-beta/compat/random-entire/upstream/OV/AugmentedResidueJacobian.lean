module

public import OV.RootCoefficientJacobian
public import OV.InterlacingCharts

/-! # Algebraic determinant for the Gamma-to-root coordinate change

Adding the total-Gamma coordinate avoids a separate simplex density theorem.
The evaluation matrix is factored through a Vandermonde matrix and the
coefficient matrix of the delete-one polynomials and the monic root polynomial.
-/

@[expose] public section

open Matrix Polynomial Finset

namespace OV.Orbital

noncomputable def augmentedRootPolynomials {N : ℕ} (x : Fin N → ℝ) : Fin (N + 1) → ℝ[X] :=
  Fin.lastCases (∏ k, (X - C (x k))) (coordinateDeletePolynomial x)

noncomputable def augmentedCoefficientMatrix {N : ℕ} (x : Fin N → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of (fun k i => (augmentedRootPolynomials x i).coeff k)

theorem augmentedRootPolynomials_natDegree_le {N : ℕ} (x : Fin N → ℝ) (i : Fin (N + 1)) :
    (augmentedRootPolynomials x i).natDegree ≤ N := by
  induction i using Fin.lastCases with
  | last =>
    simp only [augmentedRootPolynomials, Fin.lastCases_last]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun k _ => Polynomial.monic_X_sub_C (x k))]
    simp
  | cast i =>
    simp only [augmentedRootPolynomials, Fin.lastCases_castSucc, coordinateDeletePolynomial_natDegree]
    omega

theorem det_augmentedCoefficientMatrix {N : ℕ} (x : Fin N → ℝ) :
    (augmentedCoefficientMatrix x).det = (rootCoefficientMatrix x).det := by
  have hrow (i : Fin N) : augmentedCoefficientMatrix x (Fin.last N) i.castSucc = 0 := by
    simp only [augmentedCoefficientMatrix, Matrix.of_apply, augmentedRootPolynomials,
      Fin.lastCases_castSucc, Fin.val_last]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    rw [coordinateDeletePolynomial_natDegree]
    have := i.isLt
    omega
  have hlast : augmentedCoefficientMatrix x (Fin.last N) (Fin.last N) = 1 := by
    simp only [augmentedCoefficientMatrix, Matrix.of_apply, augmentedRootPolynomials,
      Fin.lastCases_last, Fin.val_last]
    have hm := Polynomial.monic_prod_X_sub_C x (univ : Finset (Fin N))
    have hd : (∏ k : Fin N, (X - C (x k))).natDegree = N := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun k _ => Polynomial.monic_X_sub_C (x k))]
      simp
    simpa only [hd] using hm.coeff_natDegree
  rw [Matrix.det_succ_row _ (Fin.last N), Finset.sum_eq_single (Fin.last N)]
  · rw [hlast, mul_one]
    have hsign : (-1 : ℝ) ^ ((Fin.last N).val + (Fin.last N).val) = 1 := by
      rw [Fin.val_last, pow_add, ← mul_pow]
      norm_num
    rw [hsign, one_mul]
    congr 1
    ext i j
    simp [Matrix.submatrix_apply, Fin.succAbove_last, augmentedCoefficientMatrix,
      augmentedRootPolynomials, rootCoefficientMatrix]
  · intro j _ hj
    induction j using Fin.lastCases with
    | last => exact (hj rfl).elim
    | cast j => rw [hrow]; simp
  · simp

noncomputable def augmentedEvaluationMatrix {N : ℕ} (y : Fin (N + 1) → ℝ) (x : Fin N → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of (fun j i => (augmentedRootPolynomials x i).eval (y j))

theorem augmentedEvaluationMatrix_factorization {N : ℕ}
    (y : Fin (N + 1) → ℝ) (x : Fin N → ℝ) :
    augmentedEvaluationMatrix y x = Matrix.vandermonde y * augmentedCoefficientMatrix x :=
  eval_coefficientMatrix y (augmentedRootPolynomials x)
    (fun i => lt_of_le_of_lt (augmentedRootPolynomials_natDegree_le x i) (Nat.lt_succ_self N))

theorem abs_det_augmentedEvaluationMatrix {N : ℕ}
    (y : Fin (N + 1) → ℝ) (x : Fin N → ℝ) (hx : Function.Injective x) :
    |(augmentedEvaluationMatrix y x).det| =
      |(Matrix.vandermonde y).det| * |(Matrix.vandermonde x).det| := by
  rw [augmentedEvaluationMatrix_factorization, Matrix.det_mul, abs_mul,
    det_augmentedCoefficientMatrix, abs_det_rootCoefficientMatrix x hx]

end OV.Orbital
