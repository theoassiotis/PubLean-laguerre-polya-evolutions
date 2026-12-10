module

public import LaguerreGeneral.Internal.PolynomialCoefficientDerivation
public import LaguerreGeneral.Internal.PolynomialCalculus
import Mathlib.Tactic

public section

open scoped BigOperators
open Polynomial

namespace LaguerreGeneral.Internal

lemma eval_polynomialCoefficientDerivation {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (d : Derivation R A A) (t : A) (P : Polynomial A) :
    Polynomial.eval t (polynomialCoefficientDerivation d P) = PolynomialModule.eval t (d.mapCoeffs P) := by
  have heval (Q : PolynomialModule A A) :
      Polynomial.eval t (PolynomialModule.equivPolynomialSelf Q) = PolynomialModule.eval t Q := by
    induction Q using PolynomialModule.induction_linear with
    | zero => simp only [map_zero, Polynomial.eval_zero]
    | add Q S hQ hS => simp only [map_add, Polynomial.eval_add, hQ, hS]
    | single n a =>
      simp only [PolynomialModule.equivPolynomialSelf_apply_eq, PolynomialModule.equivPolynomial_single,
        Polynomial.eval_monomial, PolynomialModule.eval_single, smul_eq_mul, mul_comm]
  exact heval _

lemma derivation_eval_of_constant {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (d : Derivation R A A) (t : A) (ht : d t = 0) (P : Polynomial A) :
    d (Polynomial.eval t P) = Polynomial.eval t (polynomialCoefficientDerivation d P) := by
  rw [Derivation.apply_eval_eq, ht, smul_zero, add_zero, eval_polynomialCoefficientDerivation]

lemma eval_polynomial_state (N : ℕ) (P : Polynomial (MvPolynomial (Fin N) ℝ))
    (z : ℝ) (x : Fin N → ℝ) :
    MvPolynomial.eval x (Polynomial.eval (MvPolynomial.C z) P) =
      Polynomial.eval z (Polynomial.map (MvPolynomial.eval x) P) := by
  simpa only [MvPolynomial.eval_C, Polynomial.eval_map] using
    (Polynomial.eval₂_at_apply (p := P) (MvPolynomial.eval x) (MvPolynomial.C z)).symm

lemma partialExpr_polynomial_state (N : ℕ) (P : Polynomial (MvPolynomial (Fin N) ℝ))
    (z : ℝ) (x : Fin N → ℝ) (i : Fin N) :
    partialExpr N i (fun t => Polynomial.eval z (Polynomial.map (MvPolynomial.eval t) P)) x =
      Polynomial.eval z (Polynomial.map (MvPolynomial.eval x)
        (polynomialCoefficientDerivation (MvPolynomial.pderiv i) P)) := by
  have hF : (fun t => Polynomial.eval z (Polynomial.map (MvPolynomial.eval t) P)) =
      fun t => MvPolynomial.eval t (Polynomial.eval (MvPolynomial.C z) P) := by
    funext t
    exact (eval_polynomial_state N P z t).symm
  rw [hF, partialExpr_polynomial_eval,
    derivation_eval_of_constant (MvPolynomial.pderiv i) (MvPolynomial.C z) (by exact MvPolynomial.pderiv_C),
    eval_polynomial_state]

lemma secondPartialExpr_polynomial_state (N : ℕ) (P : Polynomial (MvPolynomial (Fin N) ℝ))
    (z : ℝ) (x : Fin N → ℝ) (i : Fin N) :
    partialExpr N i (partialExpr N i
      (fun t => Polynomial.eval z (Polynomial.map (MvPolynomial.eval t) P))) x =
      Polynomial.eval z (Polynomial.map (MvPolynomial.eval x)
        (polynomialCoefficientDerivation (MvPolynomial.pderiv i)
          (polynomialCoefficientDerivation (MvPolynomial.pderiv i) P))) := by
  have hF : (fun t => Polynomial.eval z (Polynomial.map (MvPolynomial.eval t) P)) =
      fun t => MvPolynomial.eval t (Polynomial.eval (MvPolynomial.C z) P) := by
    funext t
    exact (eval_polynomial_state N P z t).symm
  rw [hF, partialExpr_partialExpr_polynomial_eval,
    derivation_eval_of_constant (MvPolynomial.pderiv i) (MvPolynomial.C z) (by exact MvPolynomial.pderiv_C),
    derivation_eval_of_constant (MvPolynomial.pderiv i) (MvPolynomial.C z) (by exact MvPolynomial.pderiv_C),
    eval_polynomial_state]

end LaguerreGeneral.Internal
