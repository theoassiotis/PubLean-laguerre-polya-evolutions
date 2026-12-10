module

public import LaguerreGeneral.Internal.PolynomialChainRule
import Mathlib.Tactic

public section

open scoped BigOperators
open MvPolynomial

namespace LaguerreGeneral.Internal

lemma b1Expr_polynomial_substitution (n m : ℕ) (A : Fin n → MvPolynomial (Fin m) ℝ)
    (p : MvPolynomial (Fin n) ℝ) (x : Fin m → ℝ) :
    b1Expr m (fun z => MvPolynomial.eval (fun k => MvPolynomial.eval z (A k)) p) x =
      ∑ k : Fin n, b1Expr m (fun z => MvPolynomial.eval z (A k)) x *
        MvPolynomial.eval (fun k => MvPolynomial.eval x (A k)) (MvPolynomial.pderiv k p) := by
  simp only [b1Expr, partialExpr_polynomial_substitution, partialExpr_polynomial_eval, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma b3Expr_polynomial_substitution (n m : ℕ) (A : Fin n → MvPolynomial (Fin m) ℝ)
    (p : MvPolynomial (Fin n) ℝ) (x : Fin m → ℝ) :
    b3Expr m (fun z => MvPolynomial.eval (fun k => MvPolynomial.eval z (A k)) p) x =
      ∑ k : Fin n, b3Expr m (fun z => MvPolynomial.eval z (A k)) x *
        MvPolynomial.eval (fun k => MvPolynomial.eval x (A k)) (MvPolynomial.pderiv k p) := by
  simp only [b3Expr, partialExpr_polynomial_substitution, partialExpr_polynomial_eval,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

lemma sum_strict_pairs (N : ℕ) (f : Fin N → Fin N → ℝ) :
    (∑ ij ∈ Finset.univ.filter (fun ij : Fin N × Fin N => ij.1 < ij.2), f ij.1 ij.2) =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j), f i j := by
  simp only [Finset.sum_filter, Fintype.sum_prod_type]

lemma sum_strict_pairs_uncurry (N : ℕ) (f : (Fin N × Fin N) → ℝ) :
    (∑ ij ∈ Finset.univ.filter (fun ij : Fin N × Fin N => ij.1 < ij.2), f ij) =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j), f (i, j) := by
  simp only [Finset.sum_filter, Fintype.sum_prod_type]

end LaguerreGeneral.Internal
