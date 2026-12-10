module

public import LaguerreGeneral.Definitions
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Tactic

public section

open scoped BigOperators
open MvPolynomial

namespace LaguerreGeneral.Internal

/-- Evaluating a formal partial derivative gives the actual derivative along
one updated real coordinate, at every value of that coordinate. -/
lemma hasDerivAt_polynomial_update (n : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun s => MvPolynomial.eval (Function.update x i s) p)
      (MvPolynomial.eval (Function.update x i t) (MvPolynomial.pderiv i p)) t := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simpa only [MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero] using hasDerivAt_const t c
  | add p q hp hq =>
    simpa only [map_add] using hp.fun_add hq
  | mul_X p j hp =>
    by_cases hji : j = i
    · subst j
      simpa only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, map_add,
        map_mul, MvPolynomial.eval_X, Function.update_self, map_one, mul_one] using hp.fun_mul (hasDerivAt_id' t)
    · simpa only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne hji,
        map_add, map_mul, MvPolynomial.eval_X, Function.update_of_ne hji, map_zero,
        mul_zero, add_zero] using hp.fun_mul (hasDerivAt_const t (x j))

lemma partialExpr_polynomial_eval (n : ℕ) (i : Fin n) (p : MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) :
    partialExpr n i (fun y => MvPolynomial.eval y p) x =
      MvPolynomial.eval x (MvPolynomial.pderiv i p) := by
  unfold partialExpr
  simpa only [Function.update_eq_self] using (hasDerivAt_polynomial_update n p x i (x i)).deriv

lemma partialExpr_polynomial_eval_eq (n : ℕ) (i : Fin n) (p : MvPolynomial (Fin n) ℝ) :
    partialExpr n i (fun y => MvPolynomial.eval y p) =
      fun y => MvPolynomial.eval y (MvPolynomial.pderiv i p) := by
  funext x
  exact partialExpr_polynomial_eval n i p x

lemma partialExpr_partialExpr_polynomial_eval (n : ℕ) (i j : Fin n)
    (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    partialExpr n i (partialExpr n j (fun y => MvPolynomial.eval y p)) x =
      MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv j p)) := by
  rw [partialExpr_polynomial_eval_eq, partialExpr_polynomial_eval]

/-- Coordinate mixed derivatives commute for polynomial evaluations. -/
lemma partialExpr_polynomial_comm (n : ℕ) (i j : Fin n)
    (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    partialExpr n i (partialExpr n j (fun y => MvPolynomial.eval y p)) x =
      partialExpr n j (partialExpr n i (fun y => MvPolynomial.eval y p)) x := by
  rw [partialExpr_partialExpr_polynomial_eval, partialExpr_partialExpr_polynomial_eval,
    MvPolynomial.pderiv_comm]

end LaguerreGeneral.Internal
