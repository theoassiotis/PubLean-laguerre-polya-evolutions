/- Christoffel--Darboux polynomial algebra for the pseudo-Jacobi development. -/
module
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import CauchyMoments.PseudoJacobiDensity
public import CauchyMoments.PseudoJacobiNorm
public import CauchyMoments.PseudoJacobiRecurrence
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Diagonal Christoffel--Darboux algebra

The generic finite-window theorem is mathematical infrastructure. Its actual
pseudo-Jacobi instantiation uses the proved three-term recurrence, positive
squared integral norms, and their proved ratio. The kernel is a literal finite
sum over `Fin N`; no family outside the admissible degree window is introduced.
This is the orthogonal-polynomial kernel identity, without any assertion that
it is an ensemble marginal.
-/

public section
noncomputable section
open Polynomial
namespace CauchyMoments

@[expose] def diagonalWronskian (p q : ℝ[X]) : ℝ[X] :=
  p * q.derivative - q * p.derivative

theorem diagonalWronskian_recurrence (p q : ℝ[X]) (b : ℝ) :
    diagonalWronskian q (X*q-C b*p) = q^2+C b*diagonalWronskian p q := by
  simp only [diagonalWronskian, derivative_sub, derivative_mul, derivative_X,
    derivative_C, one_mul, zero_mul, zero_add]
  ring

theorem christoffelDarboux_diagonal_of_recurrence
    (P : ℕ → ℝ[X]) (h b : ℕ → ℝ) (n : ℕ)
    (hP0 : P 0 = 1) (hP1 : P 1 = X)
    (hrec : ∀ j < n, P (j+2) = X*P (j+1)-C (b (j+1))*P j)
    (hnorm : ∀ j < n, h (j+1) = b (j+1)*h j)
    (hzero : ∀ j ≤ n, h j ≠ 0) :
    (∑ j ∈ Finset.range (n+1), C ((h j)⁻¹)*(P j)^2) =
      C ((h n)⁻¹)*diagonalWronskian (P n) (P (n+1)) := by
  induction n with
  | zero =>
    simp only [Nat.zero_add, Finset.sum_range_one, hP0, hP1, diagonalWronskian,
      derivative_X, derivative_one, mul_one, mul_zero, sub_zero, one_pow]
  | succ n ih =>
    have hrec' : ∀ j < n, P (j+2) = X*P (j+1)-C (b (j+1))*P j :=
      fun j hj => hrec j (Nat.lt_succ_of_lt hj)
    have hnorm' : ∀ j < n, h (j+1) = b (j+1)*h j :=
      fun j hj => hnorm j (Nat.lt_succ_of_lt hj)
    have hzero' : ∀ j ≤ n, h j ≠ 0 := fun j hj => hzero j (Nat.le_succ_of_le hj)
    have hscale : (h (n+1))⁻¹*b (n+1) = (h n)⁻¹ := by
      rw [inv_mul_eq_div, inv_eq_one_div]
      apply (div_eq_div_iff (hzero (n+1) (by omega)) (hzero n (by omega))).mpr
      simpa only [one_mul] using (hnorm n (Nat.lt_succ_self n)).symm
    rw [Finset.sum_range_succ, ih hrec' hnorm' hzero']
    rw [show n.succ+1 = n+2 by omega, hrec n (Nat.lt_succ_self n),
      diagonalWronskian_recurrence]
    rw [mul_add, ← mul_assoc, ← C_mul, hscale]
    ring

@[expose] def pseudoJacobiDiagonalKernel (A : ℝ) (N : ℕ) (hN : (N:ℝ)<A) : ℝ[X] :=
  ∑ j : Fin N, C ((pseudoJacobiNorm A j (by
    have hj : (j:ℝ)+1≤N := by exact_mod_cast j.isLt
    linarith))⁻¹)*(pseudoJacobiPolynomial A j (by
      exact lt_trans (by exact_mod_cast j.isLt) hN))^2

theorem pseudoJacobiDiagonalKernel_succ (A : ℝ) (N : ℕ) (hN : (N+1:ℝ)<A) :
    pseudoJacobiDiagonalKernel A (N+1) (by exact_mod_cast hN) =
      pseudoJacobiDiagonalKernel A N (by linarith) +
        C ((pseudoJacobiNorm A N (by linarith))⁻¹)*
          (pseudoJacobiPolynomial A N (by linarith))^2 := by
  unfold pseudoJacobiDiagonalKernel
  rw [Fin.sum_univ_castSucc]
  rfl

theorem pseudoJacobi_christoffelDarboux_diagonal (A : ℝ) (n : ℕ)
    (hnext : (n+1:ℝ)<A) :
    pseudoJacobiDiagonalKernel A (n+1) (by exact_mod_cast hnext) =
      C ((pseudoJacobiNorm A n (by linarith))⁻¹)*
        diagonalWronskian (pseudoJacobiPolynomial A n (by linarith))
          (pseudoJacobiPolynomial A (n+1) (by exact_mod_cast hnext)) := by
  induction n with
  | zero =>
    rw [pseudoJacobiDiagonalKernel_succ A 0 hnext]
    have hz : pseudoJacobiDiagonalKernel A 0 (by linarith)=0 := by
      simp [pseudoJacobiDiagonalKernel]
    have hp0 : pseudoJacobiPolynomial A 0 (by linarith)=1 := by
      simp [pseudoJacobiPolynomial]
    have hp1 : pseudoJacobiPolynomial A 1 (by simpa using hnext)=X := by
      simp [pseudoJacobiPolynomial]
    rw [hz, hp0, hp1]
    simp [diagonalWronskian]
  | succ n ih =>
    have hprev : (n+1:ℝ)<A := by push_cast at hnext; linarith
    have hnL2 : (n:ℝ)<A-1/2 := by linarith
    have hn1L2 : ((n+1:ℕ):ℝ)<A-1/2 := by push_cast at hnext ⊢; linarith
    have hn : (n:ℝ)<A := by linarith
    have hn1 : ((n+1:ℕ):ℝ)<A := by exact_mod_cast hprev
    have hrec := pseudoJacobiPolynomial_recurrence_all A (n+1) hn1 (by
      push_cast at hnext ⊢; linarith)
    have hrec' : pseudoJacobiPolynomial A (n+1+1) (by push_cast at hnext ⊢; linarith) =
        X*pseudoJacobiPolynomial A (n+1) hn1-C (pseudoJacobiBeta A (n+1))*
          pseudoJacobiPolynomial A n hn := by simpa only [Nat.add_sub_cancel] using hrec
    have hnorm := pseudoJacobiNorm_recurrence A (n+1) hn1L2
      (by simpa only [Nat.add_sub_cancel] using hnL2) (by
        push_cast at hnext ⊢; linarith) (by omega)
    have hscale : (pseudoJacobiNorm A (n+1) hn1L2)⁻¹*pseudoJacobiBeta A (n+1) =
        (pseudoJacobiNorm A n hnL2)⁻¹ := by
      rw [inv_mul_eq_div, inv_eq_one_div]
      apply (div_eq_div_iff (pseudoJacobiNorm_ne_zero A (n+1) hn1L2)
        (pseudoJacobiNorm_ne_zero A n hnL2)).mpr
      simpa only [one_mul, Nat.add_sub_cancel] using hnorm.symm
    rw [pseudoJacobiDiagonalKernel_succ A (n+1) hnext, ih hprev]
    rw [hrec', diagonalWronskian_recurrence]
    rw [mul_add, ←mul_assoc, ←C_mul, hscale]
    ring

theorem pseudoJacobi_christoffelDarboux_diagonal_of_pos (A : ℝ) (N : ℕ)
    (hN : (N:ℝ)<A) (hpos : 1≤N) :
    pseudoJacobiDiagonalKernel A N hN =
      C ((pseudoJacobiNorm A (N-1) (by
        have hc : ((N-1:ℕ):ℝ)=(N:ℝ)-1 := by exact_mod_cast Nat.cast_sub hpos (R:=ℝ)
        rw [hc]; linarith))⁻¹)*
        diagonalWronskian (pseudoJacobiPolynomial A (N-1) (by
          exact lt_of_le_of_lt (by exact_mod_cast Nat.sub_le N 1) hN))
          (pseudoJacobiPolynomial A N hN) := by
  have h := pseudoJacobi_christoffelDarboux_diagonal A (N-1) (by
    have hc : ((N-1:ℕ):ℝ)=(N:ℝ)-1 := by exact_mod_cast Nat.cast_sub hpos (R:=ℝ)
    rw [hc]; linarith)
  simpa only [Nat.sub_add_cancel hpos] using h

theorem pseudoJacobiDiagonalKernel_eval (A : ℝ) (N : ℕ) (hN : (N:ℝ)<A) (x : ℝ) :
    (pseudoJacobiDiagonalKernel A N hN).eval x =
      ∑ j : Fin N, (pseudoJacobiPolynomial A j (by
        exact lt_trans (by exact_mod_cast j.isLt) hN)).eval x ^2 /
          pseudoJacobiNorm A j (by
            have hj : (j:ℝ)+1≤N := by exact_mod_cast j.isLt
            linarith) := by
  simp only [pseudoJacobiDiagonalKernel, eval_finsetSum, eval_mul, eval_C,
    eval_pow, div_eq_mul_inv]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem pseudoJacobi_christoffelDarboux_diagonal_eval (A : ℝ) (n : ℕ)
    (hnext : (n+1:ℝ)<A) (x : ℝ) :
    (pseudoJacobiDiagonalKernel A (n+1) (by exact_mod_cast hnext)).eval x =
      ((pseudoJacobiPolynomial A n (by linarith)).eval x *
        (pseudoJacobiPolynomial A (n+1) (by exact_mod_cast hnext)).derivative.eval x -
        (pseudoJacobiPolynomial A (n+1) (by exact_mod_cast hnext)).eval x *
        (pseudoJacobiPolynomial A n (by linarith)).derivative.eval x) /
          pseudoJacobiNorm A n (by linarith) := by
  rw [pseudoJacobi_christoffelDarboux_diagonal A n hnext]
  simp only [diagonalWronskian, eval_mul, eval_C, eval_sub, div_eq_mul_inv]
  ring

theorem pseudoJacobiKernelPolynomial_eq_diagonalKernel (s : ℝ) (N : ℕ) (hs : 0<s) :
    pseudoJacobiKernelPolynomial s N hs =
      pseudoJacobiDiagonalKernel (s+(N:ℝ)) N (by linarith) := by
  rfl

theorem pseudoJacobiKernelPolynomial_christoffelDarboux (s : ℝ) (n : ℕ) (hs : 0<s) :
    pseudoJacobiKernelPolynomial s (n+1) hs =
      C ((pseudoJacobiNorm (s+((n+1:ℕ):ℝ)) n (by push_cast; linarith))⁻¹)*
        diagonalWronskian
          (pseudoJacobiPolynomial (s+((n+1:ℕ):ℝ)) n (by push_cast; linarith))
          (pseudoJacobiPolynomial (s+((n+1:ℕ):ℝ)) (n+1) (by linarith)) := by
  rw [pseudoJacobiKernelPolynomial_eq_diagonalKernel]
  exact pseudoJacobi_christoffelDarboux_diagonal (s+((n+1:ℕ):ℝ)) n (by push_cast; linarith)

end CauchyMoments
end
