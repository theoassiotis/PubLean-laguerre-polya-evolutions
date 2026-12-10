module

public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section

open Polynomial

namespace LaguerreGeneral.Internal

/-- A separated polynomial product, with its first factor in the inner variable. -/
noncomputable def separatedPolynomialProduct {R : Type*} [CommRing R]
    (p q : Polynomial R) : Polynomial (Polynomial R) :=
  Polynomial.C p * Polynomial.map Polynomial.C q

lemma separatedPolynomialProduct_coeff {R : Type*} [CommRing R]
    (p q : Polynomial R) (k l : ℕ) :
    ((separatedPolynomialProduct p q).coeff l).coeff k = p.coeff k * q.coeff l := by
  simp only [separatedPolynomialProduct, Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.coeff_mul_C]

lemma evalEval_separatedPolynomialProduct {R : Type*} [CommRing R]
    (p q : Polynomial R) (z t : R) :
    Polynomial.evalEval z t (separatedPolynomialProduct p q) = Polynomial.eval z p * Polynomial.eval t q := by
  simp only [separatedPolynomialProduct, Polynomial.evalEval_mul, Polynomial.evalEval_C, Polynomial.evalEval_map_C]

lemma scaled_separatedPolynomialProduct_coeff {R : Type*} [CommRing R]
    (c : R) (p q : Polynomial R) (k l : ℕ) :
    (((Polynomial.C (Polynomial.C c) * separatedPolynomialProduct p q).coeff l).coeff k) =
      c * p.coeff k * q.coeff l := by
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, separatedPolynomialProduct_coeff]
  ring

/-- Real bivariate polynomials are determined by their full real evaluations. -/
lemma bivariate_eq_of_evalEval_eq (p q : Polynomial (Polynomial ℝ))
    (h : ∀ z t : ℝ, Polynomial.evalEval z t p = Polynomial.evalEval z t q) : p = q := by
  apply Polynomial.ext
  intro l
  apply Polynomial.funext
  intro z
  have hm : Polynomial.map (Polynomial.evalRingHom z) p = Polynomial.map (Polynomial.evalRingHom z) q := by
    apply Polynomial.funext
    intro t
    simpa only [Polynomial.map_evalRingHom_eval] using h z t
  have hc := congrArg (fun P : Polynomial ℝ => P.coeff l) hm
  simpa only [Polynomial.coeff_map, Polynomial.coe_evalRingHom] using hc

end LaguerreGeneral.Internal
