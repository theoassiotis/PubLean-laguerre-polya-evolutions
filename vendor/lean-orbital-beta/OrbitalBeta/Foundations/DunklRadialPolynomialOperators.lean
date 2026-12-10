module

public import OrbitalBeta.Foundations.DunklPolynomial
public import LaguerreGeneral.Frozen.B1
public import LaguerreGeneral.Frozen.B2

/-! Exact first-order and radial second-order formulas on symmetric real
polynomials. Native B2 has interaction coefficient 2θ; the radial Dunkl
operator therefore differs by θ(N-1) times native B1. No link intertwining
is asserted. -/
@[expose] public section
noncomputable section
open MvPolynomial
open scoped BigOperators
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- On a symmetric polynomial every reflection difference vanishes. -/
theorem dunklPolynomial_of_isSymmetric {R : Type*} [CommRing R] [IsDomain R]
    (κ : R) (p : MvPolynomial σ R) (hp : p.IsSymmetric) (i : σ) :
    dunklPolynomial κ i p = pderiv i p := by
  have hzero (j : σ) : swapDividedDifference i j p = 0 :=
    swapDividedDifference_eq_zero_of_swap_eq i j p (hp (Equiv.swap i j))
  simp [dunklPolynomial_apply, hzero]

/-- The first power sum is the ordinary sum of partial derivatives. -/
theorem sum_dunklPolynomial_of_isSymmetric {R : Type*} [CommRing R] [IsDomain R]
    (κ : R) (p : MvPolynomial σ R) (hp : p.IsSymmetric) :
    (∑ i : σ, dunklPolynomial κ i p) = ∑ i : σ, pderiv i p := by
  simp_rw [dunklPolynomial_of_isSymmetric κ p hp]

/-- Exact identification with the native real coordinate-update derivative. -/
theorem eval_sum_dunklPolynomial_eq_b1Expr (N : ℕ) (κ : ℝ)
    (p : MvPolynomial (Fin N) ℝ) (hp : p.IsSymmetric) (x : Fin N → ℝ) :
    eval x (∑ i : Fin N, dunklPolynomial κ i p) =
      LaguerreGeneral.b1Expr N (fun y => eval y p) x := by
  rw [sum_dunklPolynomial_of_isSymmetric κ p hp, map_sum]
  simp only [LaguerreGeneral.b1Expr,
    LaguerreGeneral.Internal.partialExpr_polynomial_eval]

omit [Fintype σ] in
/-- Swapping variables exchanges the corresponding partial derivatives of
a symmetric polynomial. -/
theorem rename_swap_pderiv_of_isSymmetric {R : Type*} [CommRing R]
    (p : MvPolynomial σ R) (hp : p.IsSymmetric) (i j : σ) :
    rename (Equiv.swap i j) (pderiv i p) = pderiv j p := by
  rw [← pderiv_rename (Equiv.swap i j).injective i p, hp (Equiv.swap i j),
    Equiv.swap_apply_left]

/-- The second Dunkl derivative of a symmetric polynomial, evaluated away
from collisions in its indexed coordinate. -/
theorem eval_dunklPolynomial_twice_of_isSymmetric (κ : ℝ)
    (p : MvPolynomial σ ℝ) (hp : p.IsSymmetric) (x : σ → ℝ) (i : σ)
    (hx : ∀ j, j ≠ i → x i ≠ x j) :
    eval x (dunklPolynomial κ i (dunklPolynomial κ i p)) =
      eval x (pderiv i (pderiv i p)) + κ *
        ∑ j ∈ Finset.univ.erase i,
          (eval x (pderiv i p) - eval x (pderiv j p)) / (x i - x j) := by
  rw [dunklPolynomial_of_isSymmetric κ p hp, dunklPolynomial_apply,
    map_add, map_mul, eval_C, map_sum]
  have herase : (∑ j ∈ Finset.univ.erase i,
      eval x (swapDividedDifference i j (pderiv i p))) =
      ∑ j : σ, eval x (swapDividedDifference i j (pderiv i p)) := by
    simp
  rw [← herase]
  congr 2
  apply Finset.sum_congr rfl
  intro j hj
  apply (eq_div_iff (sub_ne_zero.mpr (hx j (Finset.mem_erase.mp hj).1))).mpr
  have h := congrArg (eval x) (mul_swapDividedDifference i j (pderiv i p))
  rw [rename_swap_pderiv_of_isSymmetric p hp] at h
  simpa only [map_mul, map_sub, eval_X, mul_comm] using h

/-- Transposition of a finite off-diagonal sum uses no ordering of indices. -/
theorem sum_sum_erase_transpose (F : σ → σ → ℝ) :
    (∑ i : σ, ∑ j ∈ Finset.univ.erase i, F i j) =
      ∑ i : σ, ∑ j ∈ Finset.univ.erase i, F j i := by
  simp_rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

/-- The exact finite interaction identity underlying the radial correction.
The natural subtraction formulation also includes the empty index type. -/
theorem sum_radial_difference_quotient (x v : σ → ℝ) (hx : Function.Injective x) :
    (∑ i : σ, x i * ∑ j ∈ Finset.univ.erase i, (v i - v j) / (x i - x j)) =
      2 * (∑ i : σ, (∑ j ∈ Finset.univ.erase i, x i / (x i - x j)) * v i) -
        ((Fintype.card σ - 1 : ℕ) : ℝ) * ∑ i : σ, v i := by
  have hswap := sum_sum_erase_transpose (fun i j => x i * v j / (x i - x j))
  calc
    _ = (∑ i : σ, ∑ j ∈ Finset.univ.erase i, x i * v i / (x i - x j)) -
        (∑ i : σ, ∑ j ∈ Finset.univ.erase i, x i * v j / (x i - x j)) := by
      simp_rw [Finset.mul_sum, ← mul_div_assoc, mul_sub, sub_div,
        Finset.sum_sub_distrib]
    _ = ∑ i : σ, ∑ j ∈ Finset.univ.erase i,
        (2 * x i / (x i - x j) - 1) * v i := by
      rw [hswap, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      have hne := sub_ne_zero.mpr (hx.ne (Ne.symm (Finset.mem_erase.mp hj).1))
      have hne' := sub_ne_zero.mpr (hx.ne (Finset.mem_erase.mp hj).1)
      field_simp [hne, hne']
      ring
    _ = _ := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul,
        one_mul, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      have hmul (i j : σ) : (2 * x i / (x i - x j)) * v i =
          2 * (x i / (x i - x j) * v i) := by ring
      simp_rw [hmul, ← Finset.mul_sum]

/-- Exact native B2/B1 formula for the literal radial Dunkl polynomial.
The natural subtraction coefficient includes N=0 without a separate premise. -/
theorem eval_dunklRadial_eq_b2Expr_sub_b1Expr_nat (N : ℕ) (κ : ℝ)
    (p : MvPolynomial (Fin N) ℝ) (hp : p.IsSymmetric)
    (x : Fin N → ℝ) (hx : Function.Injective x) :
    eval x (∑ i : Fin N, X i * dunklPolynomial κ i (dunklPolynomial κ i p)) =
      LaguerreGeneral.b2Expr N κ (fun y => eval y p) x -
        κ * ((N - 1 : ℕ) : ℝ) * LaguerreGeneral.b1Expr N (fun y => eval y p) x := by
  have htwice (i : Fin N) := eval_dunklPolynomial_twice_of_isSymmetric κ p hp x i
    (fun j hji => hx.ne (Ne.symm hji))
  simp only [map_sum, map_mul, eval_X, htwice, mul_add, Finset.sum_add_distrib]
  have hweighted : (∑ i : Fin N, x i * (κ *
      ∑ j ∈ Finset.univ.erase i,
        (eval x (pderiv i p) - eval x (pderiv j p)) / (x i - x j))) =
      κ * (∑ i : Fin N, x i * ∑ j ∈ Finset.univ.erase i,
        (eval x (pderiv i p) - eval x (pderiv j p)) / (x i - x j)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hweighted, sum_radial_difference_quotient x (fun i => eval x (pderiv i p)) hx]
  simp only [LaguerreGeneral.b2Expr, LaguerreGeneral.b1Expr,
    LaguerreGeneral.Internal.partialExpr_partialExpr_polynomial_eval,
    LaguerreGeneral.Internal.partialExpr_polynomial_eval, Fintype.card_fin]
  ring

/-- The native normalization written with the usual real factor N-1.
This remains true at N=0, where both sums are empty. No positivity of κ is used. -/
theorem eval_dunklRadial_eq_b2Expr_sub_b1Expr (N : ℕ) (κ : ℝ)
    (p : MvPolynomial (Fin N) ℝ) (hp : p.IsSymmetric)
    (x : Fin N → ℝ) (hx : Function.Injective x) :
    eval x (∑ i : Fin N, X i * dunklPolynomial κ i (dunklPolynomial κ i p)) =
      LaguerreGeneral.b2Expr N κ (fun y => eval y p) x -
        κ * ((N : ℝ) - 1) * LaguerreGeneral.b1Expr N (fun y => eval y p) x := by
  by_cases hN : N = 0
  · subst N
    simp [LaguerreGeneral.b2Expr, LaguerreGeneral.b1Expr]
  · have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hN), Nat.cast_one]
    rw [← hcast]
    exact eval_dunklRadial_eq_b2Expr_sub_b1Expr_nat N κ p hp x hx

end OrbitalBeta.Foundations
