module

public import LaguerreGeneral.Internal.DirichletMomentRecurrence
public import LaguerreGeneral.Internal.GeneratorPolynomials
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
open MvPolynomial

namespace LaguerreGeneral.Internal

lemma eulerPolynomial_add (n : ℕ) (p q : MvPolynomial (Fin n) ℝ) :
    eulerPolynomial n (p + q) = eulerPolynomial n p + eulerPolynomial n q := by
  unfold eulerPolynomial
  simp only [map_add, mul_add, Finset.sum_add_distrib]

lemma eulerPolynomial_monomial (n : ℕ) (d : Fin n →₀ ℕ) (c : ℝ) :
    eulerPolynomial n (MvPolynomial.monomial d c) =
      (∑ i : Fin n, d i) • MvPolynomial.monomial d c := by
  unfold eulerPolynomial
  simp only [MvPolynomial.X_mul_pderiv_monomial, Finset.sum_smul]

/-- The full-coordinate Dirichlet Stein expression, written polynomially. -/
noncomputable def dirichletSteinPolynomial (n : ℕ) (θ : ℝ) (i : Fin (n + 1))
    (P : MvPolynomial (Fin (n + 1)) ℝ) : MvPolynomial (Fin (n + 1)) ℝ :=
  MvPolynomial.X i * MvPolynomial.pderiv i P - MvPolynomial.X i * eulerPolynomial (n + 1) P +
    MvPolynomial.C θ * P - MvPolynomial.C (θ * ((n : ℝ) + 1)) * (MvPolynomial.X i * P)

lemma dirichletSteinPolynomial_add (n : ℕ) (θ : ℝ) (i : Fin (n + 1))
    (P Q : MvPolynomial (Fin (n + 1)) ℝ) :
    dirichletSteinPolynomial n θ i (P + Q) =
      dirichletSteinPolynomial n θ i P + dirichletSteinPolynomial n θ i Q := by
  simp only [dirichletSteinPolynomial, map_add, eulerPolynomial_add, mul_add]
  ring

/-- Polynomial Dirichlet integration by parts, proved from exact mixed moments
rather than differentiation of endpoint-singular densities. -/
lemma simplexPolynomialExpectation_stein (n : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (i : Fin (n + 1)) (P : MvPolynomial (Fin (n + 1)) ℝ) :
    simplexPolynomialExpectation n θ hθ (dirichletSteinPolynomial n θ i P) = 0 := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    let L := simplexPolynomialExpectation n θ hθ
    have hfirst : L (MvPolynomial.X i * MvPolynomial.pderiv i (MvPolynomial.monomial d c)) =
        (d i : ℝ) * L (MvPolynomial.monomial d c) := by
      rw [MvPolynomial.X_mul_pderiv_monomial, map_nsmul, nsmul_eq_mul]
    have hEuler : L (MvPolynomial.X i * eulerPolynomial (n + 1) (MvPolynomial.monomial d c)) =
        (∑ j, (d j : ℝ)) * L (MvPolynomial.X i * MvPolynomial.monomial d c) := by
      rw [eulerPolynomial_monomial, mul_smul_comm, map_nsmul, nsmul_eq_mul, Nat.cast_sum]
    have hC (a : ℝ) (q : MvPolynomial (Fin (n + 1)) ℝ) : L (MvPolynomial.C a * q) = a * L q := by
      rw [← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul]
    change L (dirichletSteinPolynomial n θ i (MvPolynomial.monomial d c)) = 0
    rw [dirichletSteinPolynomial, map_sub, map_add, map_sub, hfirst, hEuler, hC, hC]
    calc
      _ = (θ + (d i : ℝ)) * L (MvPolynomial.monomial d c) -
          (θ * ((n : ℝ) + 1) + ∑ j, (d j : ℝ)) * L (MvPolynomial.X i * MvPolynomial.monomial d c) := by ring
      _ = 0 := sub_eq_zero.mpr (simplexPolynomialExpectation_X_mul_monomial n θ hθ d c i).symm
  | add P Q hP hQ =>
    rw [dirichletSteinPolynomial_add, map_add, hP, hQ, add_zero]

end LaguerreGeneral.Internal
