module

public import LaguerreGeneral.Internal.InteractionPairs
public import LaguerreGeneral.Frozen.LaguerreDecomposition
public import LaguerreGeneral.Frozen.JacobiDecomposition
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
open MvPolynomial

namespace LaguerreGeneral.Internal

/-- The formal sum of first derivatives. -/
noncomputable def b1Polynomial (n : ℕ) (p : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ i, MvPolynomial.pderiv i p

/-- The formal Euler operator. -/
noncomputable def eulerPolynomial (n : ℕ) (p : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ i, MvPolynomial.X i * MvPolynomial.pderiv i p

/-- The pure second-order term with the indicated coordinate power. -/
noncomputable def powerDiffusionPolynomial (n m : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  ∑ i, MvPolynomial.X i ^ m * MvPolynomial.pderiv i (MvPolynomial.pderiv i p)

lemma b1Expr_polynomial_eval (n : ℕ) (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    b1Expr n (fun y => MvPolynomial.eval y p) x = MvPolynomial.eval x (b1Polynomial n p) := by
  unfold b1Expr b1Polynomial
  simp only [map_sum, partialExpr_polynomial_eval]

lemma b3Expr_polynomial_eval (n : ℕ) (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    b3Expr n (fun y => MvPolynomial.eval y p) x = MvPolynomial.eval x (eulerPolynomial n p) := by
  unfold b3Expr eulerPolynomial
  simp only [map_sum, map_mul, MvPolynomial.eval_X, partialExpr_polynomial_eval]

lemma eval_powerDiffusionPolynomial (n m : ℕ) (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    MvPolynomial.eval x (powerDiffusionPolynomial n m p) =
      ∑ i, (x i) ^ m * partialExpr n i (partialExpr n i (fun y => MvPolynomial.eval y p)) x := by
  unfold powerDiffusionPolynomial
  simp only [map_sum, map_mul, map_pow, MvPolynomial.eval_X,
    partialExpr_partialExpr_polynomial_eval]

lemma exists_b2_polynomial (n : ℕ) (θ : ℝ) (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) :
    ∃ B : MvPolynomial (Fin n) ℝ, ∀ x : Fin n → ℝ, Function.Injective x →
      b2Expr n θ (fun y => MvPolynomial.eval y p) x = MvPolynomial.eval x B := by
  obtain ⟨Q, hQ⟩ := exists_interaction_polynomial n 1 p hp
  refine ⟨powerDiffusionPolynomial n 1 p + MvPolynomial.C (2 * θ) * Q, ?_⟩
  intro x hx
  rw [b2Expr]
  simp only [map_add, map_mul, MvPolynomial.eval_C, eval_powerDiffusionPolynomial, pow_one]
  have hq := hQ x hx
  simp only [pow_one] at hq
  rw [hq]

lemma exists_jackDifferential_polynomial (n : ℕ) (θ : ℝ)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) :
    ∃ D : MvPolynomial (Fin n) ℝ, ∀ x : Fin n → ℝ, Function.Injective x →
      jackDifferentialExpr n θ (fun y => MvPolynomial.eval y p) x = MvPolynomial.eval x D := by
  obtain ⟨Q, hQ⟩ := exists_interaction_polynomial n 2 p hp
  refine ⟨powerDiffusionPolynomial n 2 p + MvPolynomial.C (2 * θ) * Q, ?_⟩
  intro x hx
  rw [jackDifferentialExpr]
  simp only [map_add, map_mul, MvPolynomial.eval_C, eval_powerDiffusionPolynomial]
  rw [hQ x hx]

/-- Both literal generators on a symmetric polynomial are polynomials away
from collision, with no parameter restriction needed for this algebraic fact. -/
lemma exists_generator_polynomials (n : ℕ) (d θ a b : ℝ)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) :
    ∃ L J : MvPolynomial (Fin n) ℝ, ∀ x : Fin n → ℝ, Function.Injective x →
      laguerreGeneratorExpr n d θ (fun y => MvPolynomial.eval y p) x = MvPolynomial.eval x L ∧
      jacobiGeneratorExpr n a b θ (fun y => MvPolynomial.eval y p) x = MvPolynomial.eval x J := by
  obtain ⟨B, hB⟩ := exists_b2_polynomial n θ p hp
  obtain ⟨D, hD⟩ := exists_jackDifferential_polynomial n θ p hp
  refine ⟨MvPolynomial.C 2 * B + MvPolynomial.C (θ * d) * b1Polynomial n p,
    MvPolynomial.C 2 * B - MvPolynomial.C 2 * D + MvPolynomial.C (2 * θ * a) * b1Polynomial n p -
      MvPolynomial.C (2 * θ * (a + b)) * eulerPolynomial n p, ?_⟩
  intro x hx
  rw [LaguerreGeneral.laguerre_decomposition, LaguerreGeneral.jacobi_decomposition,
    hB x hx, hD x hx, b1Expr_polynomial_eval, b3Expr_polynomial_eval]
  simp only [map_add, map_sub, map_mul, MvPolynomial.eval_C, and_self]

end LaguerreGeneral.Internal
