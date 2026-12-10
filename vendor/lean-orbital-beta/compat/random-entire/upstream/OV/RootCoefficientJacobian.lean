module

public import OV.VandermondeBound
public import Mathlib.LinearAlgebra.Vandermonde

/-! # Determinant of the root-to-coefficient differential

Evaluation of the delete-one polynomials diagonalizes their coefficient
matrix. This obtains the absolute Vandermonde determinant without assuming
a Cauchy determinant formula or selecting an ordering of polynomial roots.
-/

@[expose] public section

open Finset Polynomial Matrix

namespace OV.Orbital

noncomputable def coordinateDeletePolynomial {N : ℕ} (x : Fin N → ℝ) (i : Fin N) : ℝ[X] :=
  ∏ k ∈ univ.erase i, (X - C (x k))

noncomputable def rootCoefficientMatrix {N : ℕ} (x : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun k i => (coordinateDeletePolynomial x i).coeff k

theorem eval_coefficientMatrix {N : ℕ} (v : Fin N → ℝ) (p : Fin N → ℝ[X])
    (hp : ∀ i, (p i).natDegree < N) :
    Matrix.of (fun i j => (p j).eval (v i)) =
      Matrix.vandermonde v * Matrix.of (fun (i j : Fin N) => (p j).coeff i) := by
  ext i j
  simp_rw [Matrix.mul_apply, Matrix.of_apply, Polynomial.eval, Polynomial.eval₂_eq_sum]
  have hs : (p j).support ⊆ range N := Polynomial.supp_subset_range (hp j)
  rw [Polynomial.sum_eq_of_subset _ (fun k => zero_mul ((v i) ^ k)) hs,
    ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  simp [Matrix.vandermonde_apply, mul_comm]

theorem coordinateDeletePolynomial_natDegree {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    (coordinateDeletePolynomial x i).natDegree = N - 1 := by
  unfold coordinateDeletePolynomial
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun k _ => Polynomial.monic_X_sub_C (x k))]
  simp

theorem vandermonde_mul_rootCoefficientMatrix {N : ℕ} (x : Fin N → ℝ) :
    Matrix.vandermonde x * rootCoefficientMatrix x =
      Matrix.diagonal (fun i => ∏ k ∈ univ.erase i, (x i - x k)) := by
  change Matrix.vandermonde x * Matrix.of (fun (k i : Fin N) => (coordinateDeletePolynomial x i).coeff k) = _
  rw [← eval_coefficientMatrix x (coordinateDeletePolynomial x)
    (fun i => by rw [coordinateDeletePolynomial_natDegree]; have := i.isLt; omega)]
  ext i j
  rw [Matrix.diagonal_apply]
  unfold coordinateDeletePolynomial
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  split_ifs with he
  · subst j; rfl
  · change (∏ k ∈ univ.erase j, (x i - x k)) = 0
    exact Finset.prod_eq_zero (i := i) (by simp [he]) (sub_self (x i))

theorem abs_det_vandermonde {N : ℕ} (x : Fin N → ℝ) :
    |(Matrix.vandermonde x).det| = ∏ p ∈ OV.Ensembles.indexPairs N, |x p.1 - x p.2| := by
  rw [Matrix.det_vandermonde, Finset.abs_prod]
  simp_rw [Finset.abs_prod]
  unfold OV.Ensembles.indexPairs
  rw [Finset.prod_filter, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  have he : (Finset.univ.filter (fun j : Fin N => i < j)) = Ioi i := by ext j; simp
  rw [← Finset.prod_filter, he]
  exact Finset.prod_congr rfl (fun j _ => abs_sub_comm _ _)

theorem abs_det_vandermonde_of_antitone {N : ℕ} (x : Fin N → ℝ) (hx : Antitone x) :
    |(Matrix.vandermonde x).det| =
      ∏ p ∈ OV.Ensembles.indexPairs N, (x p.1 - x p.2) := by
  rw [abs_det_vandermonde]
  apply Finset.prod_congr rfl
  intro p hp
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  exact abs_of_nonneg (sub_nonneg.mpr (hx hlt.le))

/-- Ordered off-diagonal products are squares of unordered pair products. -/
theorem prod_offDiagonal_abs {N : ℕ} (x : Fin N → ℝ) :
    (∏ i, ∏ j ∈ univ.erase i, |x i - x j|) = |(Matrix.vandermonde x).det| ^ 2 := by
  classical
  have hsplit (i j : Fin N) :
      (if j ≠ i then |x i - x j| else 1) =
        (if i < j then |x i - x j| else 1) *
          (if j < i then |x i - x j| else 1) := by
    rcases lt_trichotomy i j with h | h | h <;> simp [h, ne_of_lt, ne_of_gt, not_lt_of_ge, le_of_lt]
  have herase (i : Fin N) : (univ : Finset (Fin N)).erase i = univ.filter (fun j => j ≠ i) := by
    ext j; simp
  simp_rw [herase, Finset.prod_filter, hsplit, Finset.prod_mul_distrib]
  conv_lhs => arg 2; rw [Finset.prod_comm]
  have hs : (∏ i : Fin N, ∏ j : Fin N, if i < j then |x j - x i| else 1) =
      ∏ i : Fin N, ∏ j : Fin N, if i < j then |x i - x j| else 1 := by
    simp_rw [abs_sub_comm]
  rw [hs, ← sq]
  congr 1
  rw [abs_det_vandermonde]
  unfold OV.Ensembles.indexPairs
  rw [Finset.prod_filter, Fintype.prod_prod_type]

/-- The absolute determinant of the coefficient differential is the
Vandermonde on the roots; only injectivity is needed, not positivity. -/
theorem abs_det_rootCoefficientMatrix {N : ℕ} (x : Fin N → ℝ) (hx : Function.Injective x) :
    |(rootCoefficientMatrix x).det| = |(Matrix.vandermonde x).det| := by
  have hd := congrArg (fun A : Matrix (Fin N) (Fin N) ℝ => |A.det|)
    (vandermonde_mul_rootCoefficientMatrix x)
  rw [Matrix.det_mul, abs_mul, Matrix.det_diagonal, Finset.abs_prod] at hd
  simp_rw [Finset.abs_prod] at hd
  rw [prod_offDiagonal_abs] at hd
  have hn : |(Matrix.vandermonde x).det| ≠ 0 :=
    abs_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hx)
  apply (mul_left_cancel₀ hn)
  simpa only [sq] using hd

end OV.Orbital
