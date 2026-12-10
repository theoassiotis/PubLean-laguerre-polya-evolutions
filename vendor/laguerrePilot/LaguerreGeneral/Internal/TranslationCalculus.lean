module

public import LaguerreGeneral.Internal.PolynomialCalculus
public import LaguerreGeneral.Internal.GeneratorPolynomials
import Mathlib.Tactic

public section

open scoped BigOperators
open MvPolynomial

namespace LaguerreGeneral.Internal

lemma b1Polynomial_add (n : ℕ) (p q : MvPolynomial (Fin n) ℝ) :
    b1Polynomial n (p + q) = b1Polynomial n p + b1Polynomial n q := by
  unfold b1Polynomial
  simp only [map_add, Finset.sum_add_distrib]

lemma b1Polynomial_X (n : ℕ) (j : Fin n) : b1Polynomial n (MvPolynomial.X j) = 1 := by
  unfold b1Polynomial
  simp only [MvPolynomial.pderiv_X, Pi.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

lemma b1Polynomial_mul_X (n : ℕ) (p : MvPolynomial (Fin n) ℝ) (j : Fin n) :
    b1Polynomial n (p * MvPolynomial.X j) = b1Polynomial n p * MvPolynomial.X j + p := by
  unfold b1Polynomial
  simp only [MvPolynomial.pderiv_mul, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [show (∑ i : Fin n, MvPolynomial.pderiv i (MvPolynomial.X j : MvPolynomial (Fin n) ℝ)) = 1 from
    b1Polynomial_X n j, mul_one]

/-- Actual derivative of a polynomial under common translation of all coordinates. -/
lemma hasDerivAt_polynomial_shift (n : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => MvPolynomial.eval (fun i => x i + s) p)
      (MvPolynomial.eval (fun i => x i + t) (b1Polynomial n p)) t := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hzero : b1Polynomial n (MvPolynomial.C c) = 0 := by
      simp only [b1Polynomial, MvPolynomial.pderiv_C, Finset.sum_const_zero]
    simpa only [MvPolynomial.eval_C, hzero, map_zero] using hasDerivAt_const t c
  | add p q hp hq =>
    simpa only [map_add, b1Polynomial_add] using hp.fun_add hq
  | mul_X p j hp =>
    simpa only [map_mul, MvPolynomial.eval_X, b1Polynomial_mul_X, map_add, mul_one] using
      hp.fun_mul ((hasDerivAt_id' t).const_add (x j))

end LaguerreGeneral.Internal
