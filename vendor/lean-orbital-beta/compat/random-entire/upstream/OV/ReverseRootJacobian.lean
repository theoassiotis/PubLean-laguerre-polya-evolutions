module

public import OV.ReverseRootChart

/-! # The reverse interlacing Jacobian without a Cauchy determinant theorem -/

@[expose] public section

open Matrix Polynomial Finset

namespace OV.Orbital

noncomputable def borderedVandermonde {N : ℕ} (x : Fin N → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of (fun i k => Fin.lastCases (fun k => if k = Fin.last N then 1 else 0)
    (fun i k => x i ^ k.val) i k)

noncomputable def reverseEvaluationMatrix {N : ℕ} (x : Fin N → ℝ) (y : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of (fun i j => Fin.lastCases 1
    (fun i => (coordinateDeletePolynomial y j).eval (x i)) i)

theorem det_borderedVandermonde {N : ℕ} (x : Fin N → ℝ) :
    (borderedVandermonde x).det = (Matrix.vandermonde x).det := by
  have hrow (i : Fin N) : borderedVandermonde x (Fin.last N) i.castSucc = 0 := by
    simp [borderedVandermonde]
  have hlast : borderedVandermonde x (Fin.last N) (Fin.last N) = 1 := by
    simp [borderedVandermonde]
  rw [Matrix.det_succ_row _ (Fin.last N), Finset.sum_eq_single (Fin.last N)]
  · rw [hlast, mul_one]
    have hsign : (-1 : ℝ) ^ ((Fin.last N).val + (Fin.last N).val) = 1 := by
      rw [Fin.val_last, pow_add, ← mul_pow]
      norm_num
    rw [hsign, one_mul]
    congr 1
    ext i j
    simp [Matrix.submatrix_apply, Fin.succAbove_last, borderedVandermonde, Matrix.vandermonde_apply]
  · intro j _ hj
    induction j using Fin.lastCases with
    | last => exact (hj rfl).elim
    | cast j => rw [hrow]; simp
  · simp

theorem reverseEvaluationMatrix_factorization {N : ℕ}
    (x : Fin N → ℝ) (y : Fin (N + 1) → ℝ) :
    reverseEvaluationMatrix x y = borderedVandermonde x * rootCoefficientMatrix y := by
  ext i j
  induction i using Fin.lastCases with
  | last =>
    have hcoeff : (coordinateDeletePolynomial y j).coeff N = 1 := by
      have hm : (coordinateDeletePolynomial y j).Monic := Polynomial.monic_prod_X_sub_C y (univ.erase j)
      simpa only [coordinateDeletePolynomial_natDegree, Nat.add_sub_cancel] using hm.coeff_natDegree
    simp [reverseEvaluationMatrix, Matrix.mul_apply, borderedVandermonde,
      rootCoefficientMatrix, hcoeff]
  | cast i =>
    have he := eval_coefficientMatrix (fun _ : Fin (N + 1) => x i) (coordinateDeletePolynomial y)
      (fun k => by rw [coordinateDeletePolynomial_natDegree]; omega)
    have hh := congrArg (fun A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ => A 0 j) he
    simpa [reverseEvaluationMatrix, Matrix.mul_apply, borderedVandermonde,
      rootCoefficientMatrix, Matrix.vandermonde_apply] using hh

noncomputable def reverseRootJacobianMatrix {N : ℕ} (x : Fin N → ℝ) (y : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of (fun i j => Fin.lastCases 1 (fun i =>
    (∏ k ∈ univ.erase i, (x i - x k))⁻¹ * (coordinateDeletePolynomial y j).eval (x i)) i)

/-- Neretin Lemma 2.3(c): the larger Vandermonde divided by the fixed smaller
Vandermonde, with the correct absolute determinant and no missing factors. -/
theorem abs_det_reverseRootJacobianMatrix {N : ℕ} (x : Fin N → ℝ) (hx : Function.Injective x)
    (y : Fin (N + 1) → ℝ) (hy : Function.Injective y) :
    |(reverseRootJacobianMatrix x y).det| = |(Matrix.vandermonde y).det| / |(Matrix.vandermonde x).det| := by
  have he : reverseRootJacobianMatrix x y = Matrix.of (fun (i j : Fin (N + 1)) =>
      Fin.lastCases 1 (fun i => (∏ k ∈ univ.erase i, (x i - x k))⁻¹) i *
        reverseEvaluationMatrix x y i j) := by
    ext i j
    induction i using Fin.lastCases <;> simp [reverseRootJacobianMatrix, reverseEvaluationMatrix]
  rw [he, Matrix.det_mul_column, abs_mul, Fin.prod_univ_castSucc]
  simp only [Fin.lastCases_castSucc, Fin.lastCases_last, mul_one]
  rw [Finset.prod_inv_distrib, abs_inv, Finset.abs_prod]
  simp_rw [Finset.abs_prod]
  rw [prod_offDiagonal_abs, reverseEvaluationMatrix_factorization, Matrix.det_mul, abs_mul,
    det_borderedVandermonde, abs_det_rootCoefficientMatrix y hy]
  have hn : |(Matrix.vandermonde x).det| ≠ 0 :=
    abs_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hx)
  field_simp

end OV.Orbital
