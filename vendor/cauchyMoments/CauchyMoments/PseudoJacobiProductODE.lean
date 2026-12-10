module
public import CauchyMoments.PseudoJacobiDerivative
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
/-!
# Polynomial differential equation for the finite pseudo-Jacobi kernel

The raising equation and its second-order factorization give a quadratic
identity for two adjacent polynomials throughout the formal range `s > 0`.
Combining this identity with the proved polynomial eigenvalue and Wronskian
identities yields a third-order differential equation for the actual finite
kernel. The conjugated moment-polynomial form is the algebraic input for the
Mellin recurrence in source Proposition 3.2 and equation (28).

Writing `A = s + N`, `B = N * (N + 2s)`, and `v = 1 + x^2`, the equivalent
weighted equation for `F = v * rho` is
`v^2 F''' + 2xv F'' + 4(B - s^2 x^2) F' + 4s^2 x F = 0`.
This file proves polynomial identities; analytic Mellin transport and
identification with the ensemble intensity are separate results.
-/

public section
noncomputable section
open Polynomial
namespace CauchyMoments
local notation "σ" => (1+(X:ℝ[X])^2)

theorem pseudoJacobiPolynomial_raise_all (A : ℝ) (n : ℕ)
    (hn : (n:ℝ)<A) (hnext : (n+1:ℝ)<A) :
    pseudoJacobiShift ((n:ℝ)+1-2*A) (pseudoJacobiPolynomial A n hn) =
      C (2*(n:ℝ)+1-2*A)*pseudoJacobiPolynomial A (n+1) (by exact_mod_cast hnext) := by
  by_cases hn1 : 1≤n
  · exact pseudoJacobiPolynomial_raise A n hn hnext hn1
  · have hn0 : n=0 := by omega
    subst n
    simp [pseudoJacobiPolynomial, pseudoJacobiShift, map_sub, map_mul]

theorem pseudoJacobiShift_lower_raise (A : ℝ) (n : ℕ) (hn : (n:ℝ)<A) :
    pseudoJacobiShift (-((n:ℝ)+1))
      (pseudoJacobiShift ((n:ℝ)+1-2*A) (pseudoJacobiPolynomial A n hn)) =
      C (((n:ℝ)+1)*((n:ℝ)+1-2*A))*pseudoJacobiPolynomial A n hn := by
  let p := pseudoJacobiPolynomial A n hn
  have hf : pseudoJacobiShift (-((n:ℝ)+1)) (pseudoJacobiShift ((n:ℝ)+1-2*A) p) =
      σ*pseudoJacobiOperator A p+C ((n:ℝ)+1-2*A)*(1-C (n:ℝ)*X^2)*p := by
    simp only [pseudoJacobiShift, pseudoJacobiOperator,
      derivative_mul, derivative_C, derivative_one, derivative_pow, derivative_X,
      map_add, map_sub, map_mul, map_ofNat, map_one, map_neg]
    simp
    norm_num only [C_ofNat]
    ring
  change _ = C (((n:ℝ)+1)*((n:ℝ)+1-2*A))*p
  rw [hf]
  have hp := pseudoJacobiPolynomial_eigen A n hn
  change pseudoJacobiOperator A p = _ at hp
  rw [hp]
  simp only [map_mul, map_add, map_sub, map_one, map_ofNat]
  ring

theorem pseudoJacobiProduct_quadratic (s : ℝ) (n : ℕ) (hs : 0<s) :
    let A := s+((n+1:ℕ):ℝ)
    let p := pseudoJacobiPolynomial A n (by dsimp [A]; push_cast; linarith)
    let q := pseudoJacobiPolynomial A (n+1) (by dsimp [A]; linarith)
    σ*p.derivative*q.derivative - C ((n:ℝ)+1)*X*p.derivative*q -
      C (((n:ℝ)+1)+2*s)*X*p*q.derivative + C (((n:ℝ)+1)*((n:ℝ)+1+2*s))*p*q = 0 := by
  let A := s+((n+1:ℕ):ℝ)
  have hn : (n:ℝ)<A := by dsimp [A]; push_cast; linarith
  have hnext : (n+1:ℝ)<A := by dsimp [A]; push_cast; linarith
  let p := pseudoJacobiPolynomial A n hn
  let q := pseudoJacobiPolynomial A (n+1) (by exact_mod_cast hnext)
  change σ*p.derivative*q.derivative - C ((n:ℝ)+1)*X*p.derivative*q -
    C (((n:ℝ)+1)+2*s)*X*p*q.derivative + C (((n:ℝ)+1)*((n:ℝ)+1+2*s))*p*q = 0
  have hr := pseudoJacobiPolynomial_raise_all A n hn hnext
  change pseudoJacobiShift ((n:ℝ)+1-2*A) p = C (2*(n:ℝ)+1-2*A)*q at hr
  have hf := pseudoJacobiShift_lower_raise A n hn
  change pseudoJacobiShift (-((n:ℝ)+1)) (pseudoJacobiShift ((n:ℝ)+1-2*A) p) =
    C (((n:ℝ)+1)*((n:ℝ)+1-2*A))*p at hf
  rw [hr, pseudoJacobiShift_C_mul] at hf
  have hprod : pseudoJacobiShift (-((n:ℝ)+1)) q *
      pseudoJacobiShift ((n:ℝ)+1-2*A) p + C (((n:ℝ)+1)*((n:ℝ)+1+2*s))*p*q=0 := by
    rw [hr]
    calc
      _ = (C (2*(n:ℝ)+1-2*A)*pseudoJacobiShift (-((n:ℝ)+1)) q)*q+
          C (((n:ℝ)+1)*((n:ℝ)+1+2*s))*p*q := by ring
      _ = 0 := by
        rw [hf]
        dsimp [A]
        push_cast
        simp only [map_add, map_sub, map_mul, map_one, map_ofNat]
        ring
  have hsigma : σ≠0 := by
    intro h
    have hc := congrArg (fun p : ℝ[X] => p.coeff 0) h
    norm_num at hc
  apply mul_left_cancel₀ hsigma
  rw [mul_zero]
  calc
    _ = pseudoJacobiShift (-((n:ℝ)+1)) q *
        pseudoJacobiShift ((n:ℝ)+1-2*A) p +
        C (((n:ℝ)+1)*((n:ℝ)+1+2*s))*p*q := by
      simp only [pseudoJacobiShift]
      dsimp [A]
      push_cast
      simp only [map_add, map_sub, map_mul, map_one, map_ofNat, map_neg]
      ring
    _ = 0 := hprod

@[expose] def pseudoJacobiProductOperator (A B : ℝ) (u : ℝ[X]) : ℝ[X] :=
  σ*u.derivative.derivative+C (2-4*A)*X*u.derivative+C (4*B-2*A)*u

theorem pseudoJacobiProductOperator_C_mul (A B c : ℝ) (u : ℝ[X]) :
    pseudoJacobiProductOperator A B (C c*u) = C c*pseudoJacobiProductOperator A B u := by
  simp only [pseudoJacobiProductOperator, derivative_C_mul]
  ring

theorem pseudoJacobiProduct_second_order (s : ℝ) (n : ℕ) (hs : 0<s) :
    let A := s+((n+1:ℕ):ℝ)
    let B := ((n:ℝ)+1)*((n:ℝ)+1+2*s)
    let p := pseudoJacobiPolynomial A n (by dsimp [A]; push_cast; linarith)
    let q := pseudoJacobiPolynomial A (n+1) (by dsimp [A]; linarith)
    pseudoJacobiProductOperator A B (p*q) = C (2*s)*X*diagonalWronskian p q := by
  let A := s+((n+1:ℕ):ℝ)
  have hn : (n:ℝ)<A := by dsimp [A]; push_cast; linarith
  have hn1 : ((n+1:ℕ):ℝ)<A := by dsimp [A]; linarith
  let p := pseudoJacobiPolynomial A n hn
  let q := pseudoJacobiPolynomial A (n+1) hn1
  have hp := pseudoJacobiPolynomial_eigen A n hn
  have hq := pseudoJacobiPolynomial_eigen A (n+1) hn1
  change pseudoJacobiOperator A p = C ((n:ℝ)*((n:ℝ)+1-2*A))*p at hp
  change pseudoJacobiOperator A q = C (((n+1:ℕ):ℝ)*(((n+1:ℕ):ℝ)+1-2*A))*q at hq
  have hc := pseudoJacobiProduct_quadratic s n hs
  change σ*p.derivative*q.derivative-C ((n:ℝ)+1)*X*p.derivative*q-
    C ((n:ℝ)+1+2*s)*X*p*q.derivative+C (((n:ℝ)+1)*((n:ℝ)+1+2*s))*p*q=0 at hc
  change pseudoJacobiProductOperator A (((n:ℝ)+1)*((n:ℝ)+1+2*s)) (p*q) =
    C (2*s)*X*diagonalWronskian p q
  simp only [pseudoJacobiProductOperator, diagonalWronskian, derivative_mul,
    derivative_add, pseudoJacobiOperator] at *
  dsimp [A] at *
  push_cast at *
  simp only [map_mul, map_add, map_sub, map_one, map_ofNat] at *
  linear_combination q*hp+p*hq+2*hc

theorem pseudoJacobiWronskian_product_operator (s : ℝ) (n : ℕ) (hs : 0<s) :
    let A := s+((n+1:ℕ):ℝ)
    let B := ((n:ℝ)+1)*((n:ℝ)+1+2*s)
    let p := pseudoJacobiPolynomial A n (by dsimp [A]; push_cast; linarith)
    let q := pseudoJacobiPolynomial A (n+1) (by dsimp [A]; linarith)
    let W := diagonalWronskian p q
    pseudoJacobiProductOperator A B (pseudoJacobiShift (2-2*A) W)+C (4*s^2)*X*W=0 := by
  let A := s+((n+1:ℕ):ℝ)
  have hn : (n:ℝ)<A := by dsimp [A]; push_cast; linarith
  have hn1 : ((n+1:ℕ):ℝ)<A := by dsimp [A]; linarith
  let p := pseudoJacobiPolynomial A n hn
  let q := pseudoJacobiPolynomial A (n+1) hn1
  let W := diagonalWronskian p q
  have he := pseudoJacobiWronskian_stein A n hn hn1
  change σ*W.derivative-2*C (A-1)*X*W=C (2*((n:ℝ)+1-A))*p*q at he
  have hstein : pseudoJacobiShift (2-2*A) W=C (-2*s)*(p*q) := by
    calc
      _ = σ*W.derivative-2*C (A-1)*X*W := by
        simp only [pseudoJacobiShift, map_sub, map_mul, map_ofNat, map_one]
        ring
      _ = C (2*((n:ℝ)+1-A))*p*q := he
      _ = _ := by
        dsimp [A]
        push_cast
        simp only [map_add, map_sub, map_mul, map_ofNat, map_one, map_neg]
        ring
  have hp := pseudoJacobiProduct_second_order s n hs
  change pseudoJacobiProductOperator A (((n:ℝ)+1)*((n:ℝ)+1+2*s)) (p*q) =
    C (2*s)*X*W at hp
  change pseudoJacobiProductOperator A (((n:ℝ)+1)*((n:ℝ)+1+2*s))
    (pseudoJacobiShift (2-2*A) W)+C (4*s^2)*X*W=0
  rw [hstein, pseudoJacobiProductOperator_C_mul, hp]
  simp only [map_mul, map_ofNat, map_neg, map_pow]
  ring

@[expose] def pseudoJacobiKernelDifferentialOperator (s : ℝ) (N : ℕ) (K : ℝ[X]) : ℝ[X] :=
  let A := s+(N:ℝ)
  let B := (N:ℝ)*((N:ℝ)+2*s)
  σ^2*K.derivative.derivative.derivative + C (8-6*A)*X*σ*K.derivative.derivative +
    (C (4*B-6*A+6)+C (12*A^2-26*A+14-4*s^2)*X^2)*K.derivative +
    C (4*(1-2*A)*((N:ℝ)-1)*((N:ℝ)+2*s-1))*X*K

theorem pseudoJacobiKernelDifferentialOperator_factorization (s : ℝ) (N : ℕ) (K : ℝ[X]) :
    pseudoJacobiKernelDifferentialOperator s N K =
      pseudoJacobiProductOperator (s+(N:ℝ)) ((N:ℝ)*((N:ℝ)+2*s))
        (pseudoJacobiShift (2-2*(s+(N:ℝ))) K)+C (4*s^2)*X*K := by
  simp only [pseudoJacobiKernelDifferentialOperator, pseudoJacobiProductOperator,
    pseudoJacobiShift, derivative_mul, derivative_C, derivative_one,
    derivative_pow, derivative_X, map_add, map_sub, map_mul, map_ofNat, map_one, map_pow]
  simp
  norm_num only [C_ofNat]
  ring

theorem pseudoJacobiKernelDifferentialOperator_C_mul (s c : ℝ) (N : ℕ) (K : ℝ[X]) :
    pseudoJacobiKernelDifferentialOperator s N (C c*K) =
      C c*pseudoJacobiKernelDifferentialOperator s N K := by
  rw [pseudoJacobiKernelDifferentialOperator_factorization,
    pseudoJacobiShift_C_mul, pseudoJacobiProductOperator_C_mul,
    pseudoJacobiKernelDifferentialOperator_factorization]
  ring

theorem pseudoJacobiKernelPolynomial_ode (s : ℝ) (n : ℕ) (hs : 0<s) :
    pseudoJacobiKernelDifferentialOperator s (n+1) (pseudoJacobiKernelPolynomial s (n+1) hs)=0 := by
  rw [pseudoJacobiKernelPolynomial_christoffelDarboux,
    pseudoJacobiKernelDifferentialOperator_C_mul,
    pseudoJacobiKernelDifferentialOperator_factorization]
  have h := pseudoJacobiWronskian_product_operator s n hs
  dsimp only at h
  have hB : ((n+1:ℕ):ℝ)*(((n+1:ℕ):ℝ)+2*s)=((n:ℝ)+1)*((n:ℝ)+1+2*s) := by push_cast; ring
  rw [hB, h, mul_zero]

@[expose] def pseudoJacobiMomentDifferentialOperator (s : ℝ) (N : ℕ) (M : ℝ[X]) : ℝ[X] :=
  let A := s+(N:ℝ)
  let B := (N:ℝ)*((N:ℝ)+2*s)
  pseudoJacobiShift (-2*A-2) (pseudoJacobiShift (-2*A-2) (pseudoJacobiShift (-2*A) M)) +
    4*(C B-C (s^2)*X^2)*pseudoJacobiShift (-2*A) M+C (4*s^2)*X*σ*M

theorem pseudoJacobiMomentDifferentialOperator_mul_sigma (s : ℝ) (N : ℕ) (K : ℝ[X]) :
    pseudoJacobiMomentDifferentialOperator s N (σ*K) =
      σ^2*pseudoJacobiKernelDifferentialOperator s N K := by
  simp only [pseudoJacobiMomentDifferentialOperator, pseudoJacobiKernelDifferentialOperator,
    pseudoJacobiShift, derivative_mul, derivative_C, derivative_one, derivative_pow,
    derivative_X, map_add, map_sub, map_mul, map_ofNat, map_one, map_pow, map_neg]
  simp
  norm_num only [C_ofNat]
  ring

theorem pseudoJacobiMomentPolynomial_ode (s : ℝ) (n : ℕ) (hs : 0<s) :
    pseudoJacobiMomentDifferentialOperator s (n+1) (pseudoJacobiMomentPolynomial s (n+1) hs)=0 := by
  rw [pseudoJacobiMomentPolynomial, pseudoJacobiMomentDifferentialOperator_mul_sigma,
    pseudoJacobiKernelPolynomial_ode, mul_zero]

theorem pseudoJacobiProduct_delta_squared (s : ℝ) (n : ℕ) (hs : 0<s) :
    let A := s+((n+1:ℕ):ℝ)
    let B := ((n:ℝ)+1)*((n:ℝ)+1+2*s)
    let p := pseudoJacobiPolynomial A n (by dsimp [A]; push_cast; linarith)
    let q := pseudoJacobiPolynomial A (n+1) (by dsimp [A]; linarith)
    let u := p*q
    let W := diagonalWronskian p q
    pseudoJacobiShift (-2*A) (pseudoJacobiShift (-2*A) u)+
      4*(C B-C (s^2)*X^2)*u-C (2*s)*X*σ*W=0 := by
  let A := s+((n+1:ℕ):ℝ)
  have hn : (n:ℝ)<A := by dsimp [A]; push_cast; linarith
  have hn1 : ((n+1:ℕ):ℝ)<A := by dsimp [A]; linarith
  let p := pseudoJacobiPolynomial A n hn
  let q := pseudoJacobiPolynomial A (n+1) hn1
  let u := p*q
  let W := diagonalWronskian p q
  let B := ((n:ℝ)+1)*((n:ℝ)+1+2*s)
  change pseudoJacobiShift (-2*A) (pseudoJacobiShift (-2*A) u)+
    4*(C B-C (s^2)*X^2)*u-C (2*s)*X*σ*W=0
  have hp := pseudoJacobiProduct_second_order s n hs
  change pseudoJacobiProductOperator A B u=C (2*s)*X*W at hp
  have heq : pseudoJacobiShift (-2*A) (pseudoJacobiShift (-2*A) u)+
      4*(C B-C (s^2)*X^2)*u = σ*pseudoJacobiProductOperator A B u := by
    simp only [pseudoJacobiShift, pseudoJacobiProductOperator, derivative_mul,
      derivative_C, derivative_one, derivative_pow, derivative_X, map_add, map_sub,
      map_mul, map_ofNat, map_pow, map_neg]
    simp
    norm_num only [C_ofNat]
    dsimp [A, B]
    push_cast
    simp only [map_add, map_mul, map_one, map_ofNat]
    ring
  rw [heq, hp]
  ring

theorem pseudoJacobiKernelPolynomial_ode_of_pos (s : ℝ) (N : ℕ) (hs : 0<s) (hN : 0<N) :
    pseudoJacobiKernelDifferentialOperator s N (pseudoJacobiKernelPolynomial s N hs)=0 := by
  cases N with
  | zero => omega
  | succ n => exact pseudoJacobiKernelPolynomial_ode s n hs

theorem pseudoJacobiMomentPolynomial_ode_of_pos (s : ℝ) (N : ℕ) (hs : 0<s) (hN : 0<N) :
    pseudoJacobiMomentDifferentialOperator s N (pseudoJacobiMomentPolynomial s N hs)=0 := by
  cases N with
  | zero => omega
  | succ n => exact pseudoJacobiMomentPolynomial_ode s n hs

end CauchyMoments
end
