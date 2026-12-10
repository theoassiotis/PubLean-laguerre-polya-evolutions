/- Algebraic residual of equation (35) of arXiv:2009.04752v2. -/
module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# The Cauchy moment difference operator

This is the literal left-hand side minus right-hand side of equation (35).
The polynomial definition has no interval or integrability assumptions.
-/

public section
noncomputable section
open Polynomial
namespace CauchyMoments

/-- The polynomial residual in equation (35). -/
@[expose] def differenceOperator (s : ℝ) (N : ℕ) (p : ℝ[X]) : ℝ[X] :=
  (2 * X + 4) * (2 * C s + 2 * X + 3) * p.comp (X + 1) +
  2 * X * (2 * X + 1 - 2 * C s) * p.comp (X - 1) -
  2 * (C (2 * (N : ℝ) * ((N : ℝ) + 2 * s)) + (2 * X + 2) ^ 2) * p

@[simp] theorem differenceOperator_zero (s : ℝ) (N : ℕ) : differenceOperator s N 0 = 0 := by
  simp [differenceOperator]

theorem differenceOperator_add (s : ℝ) (N : ℕ) (p q : ℝ[X]) :
    differenceOperator s N (p + q) = differenceOperator s N p + differenceOperator s N q := by
  simp only [differenceOperator, add_comp]
  ring

theorem differenceOperator_sub (s : ℝ) (N : ℕ) (p q : ℝ[X]) :
    differenceOperator s N (p - q) = differenceOperator s N p - differenceOperator s N q := by
  simp only [differenceOperator, sub_comp]
  ring

theorem differenceOperator_C_mul (s : ℝ) (N : ℕ) (c : ℝ) (p : ℝ[X]) :
    differenceOperator s N (C c * p) = C c * differenceOperator s N p := by
  simp only [differenceOperator, mul_comp, C_comp]
  ring

theorem differenceOperator_expanded (s : ℝ) (N : ℕ) (p : ℝ[X]) :
    differenceOperator s N p =
      C 4 * X ^ 2 * p.comp (X + 1) + C (4*s+14) * X * p.comp (X+1) +
      C (8*s+12) * p.comp (X+1) + C 4 * X^2 * p.comp (X-1) +
      C (2-4*s) * X * p.comp (X-1) - C 8 * X^2 * p - C 16 * X * p -
      C (8+4*(N:ℝ)*((N:ℝ)+2*s)) * p := by
  simp only [differenceOperator, map_add, map_mul, map_sub, map_ofNat]
  ring

theorem differenceOperator_eval (s : ℝ) (N : ℕ) (p : ℝ[X]) (x : ℝ) :
    (differenceOperator s N p).eval x =
    (2*x+4)*(2*s+2*x+3)*p.eval (x+1) +
    2*x*(2*x+1-2*s)*p.eval (x-1) -
    2*(2*(N:ℝ)*((N:ℝ)+2*s)+(2*x+2)^2)*p.eval x := by
  simp [differenceOperator]

theorem coeff_shift_neg (n m : ℕ) :
    (((X-1 : ℝ[X])^n).coeff m) = (-1:ℝ)^(n-m) * (n.choose m : ℝ) := by
  simpa only [C_neg, C_1, sub_eq_add_neg] using coeff_X_add_C_pow (-1:ℝ) n m

theorem coeff_operator_X_pow (s : ℝ) (N n m : ℕ) :
    (differenceOperator s N (X^n)).coeff (m+2) =
    4 * (n.choose m : ℝ) + (4*s+14)*(n.choose (m+1):ℝ) +
    (8*s+12)*(n.choose (m+2):ℝ) +
    4*((-1:ℝ)^(n-m)*(n.choose m:ℝ)) +
    (2-4*s)*((-1:ℝ)^(n-(m+1))*(n.choose (m+1):ℝ)) -
    8*(if m=n then 1 else 0) - 16*(if m+1=n then 1 else 0) -
    (8+4*(N:ℝ)*((N:ℝ)+2*s))*(if m+2=n then 1 else 0) := by
  rw [differenceOperator_expanded]
  simp only [X_pow_comp]
  simp only [coeff_add, coeff_sub, mul_assoc, coeff_C_mul, coeff_X_pow_mul,
    show m+2 = (m+1)+1 by omega, coeff_X_mul,
    coeff_X_add_one_pow, coeff_shift_neg, coeff_X_pow]

end CauchyMoments
end
