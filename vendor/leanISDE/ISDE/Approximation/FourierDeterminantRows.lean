import ISDE.Approximation.SplineFourier
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Matrix.Block

/-! The elementary determinant operation in Proposition 2.43 of
arXiv:2408.00717v2. The proof uses the unit triangular change of basis
from monomials to monomials times linear factors. -/

open Polynomial Matrix
open scoped BigOperators

namespace ISDE.Approximation

private noncomputable def prefixFourierPolynomial {K : ℕ} (a : Fin K → ℂ) (i : Fin K) :
    Polynomial ℂ :=
  X ^ i.val * ∏ j > i, (1 + C (a j) * X)

private theorem natDegree_fourierLinear_le (a : ℂ) :
    (1 + C a * X : Polynomial ℂ).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
  exact (Polynomial.natDegree_mul_le).trans (by simp)

private theorem natDegree_prefixFourierPolynomial_lt {K : ℕ} (a : Fin K → ℂ) (i : Fin K) :
    (prefixFourierPolynomial a i).natDegree < K := by
  let q : Polynomial ℂ := ∏ j > i, (1 + C (a j) * X)
  have hprod : q.natDegree ≤ K - 1 - i.val := by
    calc
      _ ≤ ∑ j > i, (1 + C (a j) * X).natDegree := Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _j > i, (1 : ℕ) :=
        Finset.sum_le_sum (f := fun j => (1 + C (a j) * X).natDegree)
          fun j _ => natDegree_fourierLinear_le (a j)
      _ = _ := by simp [Fin.card_Ioi]
  unfold prefixFourierPolynomial
  change (X ^ i.val * q).natDegree < K
  have hd : (X ^ i.val * q).natDegree ≤ i.val + q.natDegree := by
    simpa only [Polynomial.natDegree_X_pow] using
      (Polynomial.natDegree_mul_le (p := X ^ i.val) (q := q))
  omega

private theorem prefixFourierPolynomial_coeff_self {K : ℕ}
    (a : Fin K → ℂ) (i : Fin K) : (prefixFourierPolynomial a i).coeff i.val = 1 := by
  simp [prefixFourierPolynomial, Polynomial.coeff_X_pow_mul', Polynomial.coeff_zero_prod,
    Polynomial.coeff_add]

private theorem prefixFourierPolynomial_coeff_of_lt {K : ℕ}
    (a : Fin K → ℂ) {i j : Fin K} (h : j < i) :
    (prefixFourierPolynomial a i).coeff j.val = 0 := by
  simp [prefixFourierPolynomial, Polynomial.coeff_X_pow_mul', Nat.not_le.mpr (Fin.lt_def.mp h)]

/-- Removing factors from shorter rows in exactly this triangular pattern
does not change the determinant. The common factor `P` stays in each column. -/
theorem det_prefixFourier_factors {K : ℕ} (a z P : Fin K → ℂ) :
    (Matrix.of (fun i j => ((z j) ^ i.val * ∏ l > i, (1 + a l * z j)) * P j)
      : Matrix (Fin K) (Fin K) ℂ).det =
    (Matrix.of (fun i j => (z j) ^ i.val * P j) : Matrix (Fin K) (Fin K) ℂ).det := by
  let A : Matrix (Fin K) (Fin K) ℂ := Matrix.of fun i j => (prefixFourierPolynomial a i).coeff j.val
  let B : Matrix (Fin K) (Fin K) ℂ := Matrix.of fun i j => (z j) ^ i.val * P j
  have hA : A.IsUpperTriangular := by
    intro i j hij
    exact prefixFourierPolynomial_coeff_of_lt a hij
  have hdet : A.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hA]
    exact Finset.prod_eq_one fun i _ => prefixFourierPolynomial_coeff_self a i
  have hAB : A * B = Matrix.of (fun i j => ((z j) ^ i.val * ∏ l > i, (1 + a l * z j)) * P j) := by
    ext i j
    have h := (prefixFourierPolynomial a i).eval_eq_sum_range'
      (natDegree_prefixFourierPolynomial_lt a i) (z j)
    have h' : (z j) ^ i.val * ∏ l > i, (1 + a l * z j) =
        ∑ k : Fin K, (prefixFourierPolynomial a i).coeff k.val * (z j) ^ k.val := by
      rw [Fin.sum_univ_eq_sum_range (fun k => (prefixFourierPolynomial a i).coeff k * (z j) ^ k)]
      simpa [prefixFourierPolynomial, Polynomial.eval_prod] using h
    simp only [Matrix.mul_apply, Matrix.of_apply, A, B, ← mul_assoc, ← Finset.sum_mul]
    rw [h']
  rw [← hAB, Matrix.det_mul, hdet, one_mul]

end ISDE.Approximation
