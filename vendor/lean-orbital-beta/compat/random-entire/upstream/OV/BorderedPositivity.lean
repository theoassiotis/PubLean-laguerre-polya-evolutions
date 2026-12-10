module

public import OV.ReverseResidues

/-! # The positive domain in Neretin's reverse substitution -/

@[expose] public section

open Polynomial Finset

namespace OV.Orbital

theorem rootPolynomial_eval_zero {N : ℕ} (x : Tuple N) :
    (rootPolynomial x).eval 0 = (-1 : ℝ) ^ N * ∏ i, x.x i := by
  simp only [rootPolynomial, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, zero_sub]
  rw [Finset.prod_neg]
  simp

theorem coordinateDeletePolynomial_eval_div {N : ℕ} (x : Tuple N) (i : Fin N) (t : ℝ)
    (ht : t ≠ x.x i) :
    (coordinateDeletePolynomial x.x i).eval t = (rootPolynomial x).eval t / (t - x.x i) := by
  apply (eq_div_iff (sub_ne_zero.mpr ht)).mpr
  simp only [coordinateDeletePolynomial, rootPolynomial, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]
  simpa only [mul_comm] using Finset.mul_prod_erase univ (fun k : Fin N => t - x.x k) (mem_univ i)

theorem borderedPolynomial_eval_factor {N : ℕ} (x : Tuple N) (ξ : Fin N → ℝ) (η t : ℝ)
    (ht : ∀ i, t ≠ x.x i) :
    (borderedPolynomial x ξ η).eval t =
      (rootPolynomial x).eval t * (t - η - ∑ i, ξ i / (t - x.x i)) := by
  simp only [borderedPolynomial, residuePolynomial, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_finsetSum]
  simp_rw [coordinateDeletePolynomial_eval_div x _ t (ht _)]
  rw [mul_sub, Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro i _
    ring

/-- Product of the larger roots in terms of the residue and trace coordinates.
This identity is valid before imposing positivity on the larger row. -/
theorem bordered_roots_product {N : ℕ} (x : Tuple N) (ξ : Fin N → ℝ) (η : ℝ)
    (hx : ∀ i, x.x i ≠ 0) (y : Tuple (N + 1))
    (he : borderedPolynomial x ξ η = rootPolynomial y) :
    (∏ j, y.x j) = (∏ i, x.x i) * (η - ∑ i, ξ i / x.x i) := by
  have hp := borderedPolynomial_eval_factor x ξ η 0 (fun i => (hx i).symm)
  rw [he, rootPolynomial_eval_zero, rootPolynomial_eval_zero] at hp
  simp only [zero_sub, div_neg, Finset.sum_neg_distrib, sub_neg_eq_add] at hp
  have hc : (-1 : ℝ) ^ (N + 1) * (∏ j, y.x j) =
      (-1 : ℝ) ^ (N + 1) * ((∏ i, x.x i) * (η - ∑ i, ξ i / x.x i)) := by
    rw [hp, pow_succ]
    ring
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0)) hc

theorem positive_top_iff_positive_product {N : ℕ} (x : Tuple N) (hx : ∀ i, 0 < x.x i)
    (y : Tuple (N + 1)) (h : StrictInterlaces x y) :
    (∀ j, 0 < y.x j) ↔ 0 < ∏ j, y.x j := by
  constructor
  · intro hy; exact Finset.prod_pos (fun j _ => hy j)
  · intro hp
    have hi (i : Fin N) : 0 < y.x i.castSucc := (hx i).trans (h i).1
    have hprod : 0 < ∏ i : Fin N, y.x i.castSucc := Finset.prod_pos (fun i _ => hi i)
    rw [Fin.prod_univ_castSucc] at hp
    have hlast : 0 < y.x (Fin.last N) := (mul_pos_iff_of_pos_left hprod).mp hp
    intro j
    induction j using Fin.lastCases with
    | last => exact hlast
    | cast j => exact hi j

/-- Neretin Lemma 2.3(b), with the source's trace-coordinate inequality. -/
theorem borderedRoots_positive_iff {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x)
    (hx0 : ∀ i, 0 < x.x i) (ξ : Fin N → ℝ) (hξ : ∀ i, 0 < ξ i) (η : ℝ) :
    (∀ j, 0 < (borderedRoots x hx ξ hξ η).x j) ↔ (∑ i, ξ i / x.x i) < η := by
  rw [positive_top_iff_positive_product x hx0 _ (borderedRoots_spec x hx ξ hξ η).1,
    bordered_roots_product x ξ η (fun i => (hx0 i).ne') _ (borderedRoots_spec x hx ξ hξ η).2]
  rw [mul_pos_iff_of_pos_left (Finset.prod_pos (fun i _ => hx0 i)), sub_pos]

end OV.Orbital
