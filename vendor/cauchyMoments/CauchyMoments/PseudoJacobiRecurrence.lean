module
public import CauchyMoments.PseudoJacobiPolynomial
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
/-!
# Pseudo-Jacobi three-term recurrence

The literal finite-series polynomials satisfy the monic three-term recurrence.
Raising and lowering differential shifts are identified by the proved
second-order eigenvalue uniqueness theorem. No orthogonality or norm formula
is assumed here. The formal algebraic range is `n + 1 < A`.
-/

public section
noncomputable section
open Polynomial
namespace CauchyMoments

@[expose] def pseudoJacobiShift (d : ℝ) (p : ℝ[X]) : ℝ[X] :=
  (1+X^2)*p.derivative+C d*X*p

theorem pseudoJacobiShift_C_mul (d a : ℝ) (p : ℝ[X]) :
    pseudoJacobiShift d (C a*p) = C a*pseudoJacobiShift d p := by
  simp only [pseudoJacobiShift, derivative_C_mul]
  ring

theorem pseudoJacobiOperator_shift (A d : ℝ) (p : ℝ[X]) :
    pseudoJacobiOperator A (pseudoJacobiShift d p) =
    pseudoJacobiShift d (pseudoJacobiOperator A p) +
      C (2*d+2*A)*pseudoJacobiShift d p +
      2*X*(pseudoJacobiOperator A p-C (d*(d+2*A-1))*p) := by
  simp only [pseudoJacobiOperator, pseudoJacobiShift, derivative_mul, derivative_C,
    derivative_X, derivative_one, derivative_pow, Nat.cast_ofNat, zero_add,
    zero_mul, mul_one, map_add, map_sub, map_mul, map_ofNat]
  simp
  ring

theorem pseudoJacobiShift_eigen (A d : ℝ) (p : ℝ[X])
    (h : pseudoJacobiOperator A p = C (d*(d+2*A-1))*p) :
    pseudoJacobiOperator A (pseudoJacobiShift d p) =
      C (d*(d+2*A-1)+2*d+2*A)*pseudoJacobiShift d p := by
  rw [pseudoJacobiOperator_shift, h, sub_self, mul_zero, add_zero,
    pseudoJacobiShift_C_mul]
  simp only [map_add, map_sub, map_mul, map_ofNat]
  ring

theorem coeff_pseudoJacobiShift_succ (d : ℝ) (p : ℝ[X]) (k : ℕ) :
    (pseudoJacobiShift d p).coeff (k+1) =
      p.coeff (k+2)*(k+2)+p.coeff k*((k:ℝ)+d) := by
  rw [pseudoJacobiShift, add_mul, one_mul, coeff_add, coeff_add]
  rw [show C d*X*p=C d*(X*p) by ring, coeff_C_mul, coeff_X_mul,
    coeff_derivative]
  have hx : (X^2*p.derivative).coeff (k+1) = p.coeff k*k := by
    cases k with
    | zero => simp [coeff_X_pow_mul']
    | succ k =>
      rw [show k+1+1=k+2 by omega, coeff_X_pow_mul]
      simp only [coeff_derivative]
      simp
  rw [hx]
  push_cast
  ring

theorem natDegree_pseudoJacobiShift_le (d : ℝ) (p : ℝ[X]) (n : ℕ)
    (hn : 1≤n) (hp : p.natDegree≤n) :
    (pseudoJacobiShift d p).natDegree≤n+1 := by
  unfold pseudoJacobiShift
  apply natDegree_add_le_of_degree_le
  · apply (natDegree_mul_le).trans
    have hd := (natDegree_derivative_le p).trans (Nat.sub_le_sub_right hp 1)
    have hf : (1+X^2 : ℝ[X]).natDegree≤2 := by
      exact natDegree_add_le_of_degree_le (by simp) (by simp)
    omega
  · have hm := @natDegree_mul_le ℝ _ (C d*X) p
    have hc : (C d*X : ℝ[X]).natDegree≤1 := by
      exact (natDegree_mul_le).trans (by simp)
    omega

theorem pseudoJacobiShift_as_coeff_mul (A d : ℝ) (n m : ℕ)
    (hn : (n:ℝ)<A) (hm : (m:ℝ)<A)
    (hbig : (n+1:ℝ)<A) (hn1 : 1≤n)
    (hd : d*(d+2*A-1)=(n:ℝ)*((n:ℝ)+1-2*A))
    (he : d*(d+2*A-1)+2*d+2*A=(m:ℝ)*((m:ℝ)+1-2*A)) :
    pseudoJacobiShift d (pseudoJacobiPolynomial A n hn) =
      C ((pseudoJacobiShift d (pseudoJacobiPolynomial A n hn)).coeff m)*
        pseudoJacobiPolynomial A m hm := by
  let q := pseudoJacobiShift d (pseudoJacobiPolynomial A n hn)
  have hq : pseudoJacobiOperator A q=C ((m:ℝ)*((m:ℝ)+1-2*A))*q := by
    have h := pseudoJacobiShift_eigen A d (pseudoJacobiPolynomial A n hn) (by
      rw [hd, pseudoJacobiPolynomial_eigen])
    simpa only [he] using h
  have hdeg : (q.natDegree:ℝ)<A := by
    have hle := natDegree_pseudoJacobiShift_le d
      (pseudoJacobiPolynomial A n hn) n hn1
      (natDegree_pseudoJacobiPolynomial_le A n hn)
    exact lt_of_le_of_lt (by exact_mod_cast hle) hbig
  have heq := eq_C_mul_pseudoJacobiPolynomial_of_eigen A m hm q hdeg hq
  have hc : q.coeff m=q.leadingCoeff := by
    conv_lhs => rw [heq]
    rw [coeff_C_mul, coeff_pseudoJacobiPolynomial_top, mul_one]
  change q=C (q.coeff m)*pseudoJacobiPolynomial A m hm
  rw [hc]
  exact heq

theorem pseudoJacobiPolynomial_raise (A : ℝ) (n : ℕ)
    (hn : (n:ℝ)<A) (hnext : (n+1:ℝ)<A) (hn1 : 1≤n) :
    pseudoJacobiShift ((n:ℝ)+1-2*A) (pseudoJacobiPolynomial A n hn) =
      C (2*(n:ℝ)+1-2*A)*pseudoJacobiPolynomial A (n+1) (by exact_mod_cast hnext) := by
  have h := pseudoJacobiShift_as_coeff_mul A ((n:ℝ)+1-2*A) n (n+1) hn
    (by exact_mod_cast hnext) hnext hn1 (by ring) (by push_cast; ring)
  rw [h, coeff_pseudoJacobiShift_succ, coeff_pseudoJacobiPolynomial_top]
  have hz : (pseudoJacobiPolynomial A n hn).coeff (n+2)=0 :=
    coeff_eq_zero_of_natDegree_lt ((natDegree_pseudoJacobiPolynomial_le A n hn).trans_lt (by omega))
  rw [hz]
  congr 2
  ring

theorem pseudoJacobiPolynomial_lower (A : ℝ) (n : ℕ)
    (hn : (n:ℝ)<A) (hnext : (n+1:ℝ)<A) (hn1 : 1≤n) :
    pseudoJacobiShift (-(n:ℝ)) (pseudoJacobiPolynomial A n hn) =
      C ((n:ℝ)*(2*A-n)/(2*A-2*n+1))*
        pseudoJacobiPolynomial A (n-1) (by exact lt_of_le_of_lt (by exact_mod_cast Nat.sub_le n 1) hn) := by
  have hprev : ((n-1:ℕ):ℝ)<A := by
    exact lt_of_le_of_lt (by exact_mod_cast Nat.sub_le n 1) hn
  have hmcast : ((n-1:ℕ):ℝ)=(n:ℝ)-1 := by exact_mod_cast Nat.cast_sub (by omega : 1≤n) (R:=ℝ)
  have h := pseudoJacobiShift_as_coeff_mul A (-(n:ℝ)) n (n-1) hn hprev hnext hn1
    (by ring) (by rw [hmcast]; ring)
  rw [h]
  congr 2
  have hden : 2*A-2*(n:ℝ)+1 ≠0 := by linarith
  by_cases hn2 : 2≤n
  · have hc := coeff_pseudoJacobiShift_succ (-(n:ℝ)) (pseudoJacobiPolynomial A n hn) (n-2)
    rw [show n-2+1=n-1 by omega, show n-2+2=n by omega,
      coeff_pseudoJacobiPolynomial_top] at hc
    have heven := coeff_pseudoJacobiPolynomial_even A n 1 hn (by omega)
    simp only [Nat.mul_one] at heven
    rw [heven] at hc
    rw [hc]
    have hcast : ((n-2:ℕ):ℝ)=(n:ℝ)-2 := by exact_mod_cast Nat.cast_sub hn2 (R:=ℝ)
    rw [hcast]
    have hs := pseudoJacobiCoefficient_step A n 0 hn (by omega)
    simp only [Nat.cast_zero, zero_add, Nat.mul_zero, Nat.sub_zero,
      pseudoJacobiCoefficient_zero, mul_one] at hs
    field_simp
    nlinarith [hs]
  · have hnEq : n=1 := by omega
    subst n
    have hp1 : pseudoJacobiPolynomial A 1 hn=X := by
      simp [pseudoJacobiPolynomial]
    rw [hp1]
    have hl : (1:ℝ)*(2*A-1)/(2*A-2*1+1)=1 := by
      apply (div_eq_one_iff_eq (by linarith : 2*A-2*1+1≠0)).mpr
      ring
    norm_num only [Nat.cast_one, Nat.sub_self] at *
    rw [hl]
    simp [pseudoJacobiShift]

@[expose] def pseudoJacobiBeta (A : ℝ) (n : ℕ) : ℝ :=
  (n:ℝ)*(2*A-n)/((2*A-2*n-1)*(2*A-2*n+1))

theorem pseudoJacobiPolynomial_recurrence (A : ℝ) (n : ℕ)
    (hn : (n:ℝ)<A) (hnext : (n+1:ℝ)<A) (hn1 : 1≤n) :
    pseudoJacobiPolynomial A (n+1) (by exact_mod_cast hnext) =
      X*pseudoJacobiPolynomial A n hn - C (pseudoJacobiBeta A n)*
        pseudoJacobiPolynomial A (n-1) (by exact lt_of_le_of_lt (by exact_mod_cast Nat.sub_le n 1) hn) := by
  have hr : 2*(n:ℝ)+1-2*A≠0 := by linarith
  have hden : 2*A-2*(n:ℝ)+1≠0 := by linarith
  have hrC : C (2*(n:ℝ)+1-2*A)≠(0:ℝ[X]) := by exact fun h => hr (C_injective (h.trans (map_zero C).symm))
  apply mul_left_cancel₀ hrC
  have hraise := pseudoJacobiPolynomial_raise A n hn hnext hn1
  have hlower := pseudoJacobiPolynomial_lower A n hn hnext hn1
  have hscale : (2*(n:ℝ)+1-2*A)*pseudoJacobiBeta A n =
      -((n:ℝ)*(2*A-n)/(2*A-2*n+1)) := by
    unfold pseudoJacobiBeta
    have hD : 2*A-2*(n:ℝ)-1≠0 := by linarith
    rw [show 2*(n:ℝ)+1-2*A=-(2*A-2*n-1) by ring,
      neg_mul, ←mul_div_assoc]
    rw [mul_div_mul_left _ _ hD]
  rw [←hraise]
  have hs : pseudoJacobiShift ((n:ℝ)+1-2*A) (pseudoJacobiPolynomial A n hn) =
      pseudoJacobiShift (-(n:ℝ)) (pseudoJacobiPolynomial A n hn) +
        C (2*(n:ℝ)+1-2*A)*X*pseudoJacobiPolynomial A n hn := by
    simp only [pseudoJacobiShift, map_add, map_sub, map_mul, map_ofNat, map_neg]
    ring
  have hscaleC : C (2*(n:ℝ)+1-2*A)*C (pseudoJacobiBeta A n) =
      -(C ((n:ℝ)*(2*A-n)/(2*A-2*n+1)) : ℝ[X]) := by
    rw [←map_mul, hscale, map_neg]
  rw [hs, hlower]
  calc
    _ = C (2*(n:ℝ)+1-2*A)*(X*pseudoJacobiPolynomial A n hn) -
        (C (2*(n:ℝ)+1-2*A)*C (pseudoJacobiBeta A n))*
          pseudoJacobiPolynomial A (n-1) (by exact lt_of_le_of_lt (by exact_mod_cast Nat.sub_le n 1) hn) := by
      rw [hscaleC]
      ring
    _ = _ := by ring

@[simp] theorem pseudoJacobiBeta_zero (A : ℝ) : pseudoJacobiBeta A 0=0 := by
  simp [pseudoJacobiBeta]

theorem pseudoJacobiPolynomial_recurrence_all (A : ℝ) (n : ℕ)
    (hn : (n:ℝ)<A) (hnext : (n+1:ℝ)<A) :
    pseudoJacobiPolynomial A (n+1) (by exact_mod_cast hnext) =
      X*pseudoJacobiPolynomial A n hn - C (pseudoJacobiBeta A n)*
        pseudoJacobiPolynomial A (n-1) (by exact lt_of_le_of_lt (by exact_mod_cast Nat.sub_le n 1) hn) := by
  by_cases hn1 : 1≤n
  · exact pseudoJacobiPolynomial_recurrence A n hn hnext hn1
  · have hn0 : n=0 := by omega
    subst n
    simp [pseudoJacobiPolynomial]

end CauchyMoments
end
