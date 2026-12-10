module

public import LaguerreEvolution.Imports
import Mathlib.Tactic

/-! A concrete warning about totalized collision values: the literal Jacobi
expression on a collision is not its continuous polynomial extension. These
calculations do not assert or construct a stochastic entrance law. -/

public section

open MvPolynomial
open scoped BigOperators

namespace LaguerreGeneral.Internal

lemma jacobiGenerator_zero_at_origin (n : ℕ) (b θ : ℝ) (f : (Fin n → ℝ) → ℝ) :
    jacobiGeneratorExpr n 0 b θ f 0 = 0 := by
  simp [jacobiGeneratorExpr]

lemma jacobi_two_trace_injective (θ : ℝ) (x : Fin 2 → ℝ) (hx : Function.Injective x) :
    jacobiGeneratorExpr 2 0 0 θ
      (fun y => MvPolynomial.eval y (MvPolynomial.X 0 + MvPolynomial.X 1)) x =
        4 * θ * (1 - x 0 - x 1) := by
  have h01 : x 0 - x 1 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have h10 : x 1 - x 0 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  rw [jacobiGenerator_polynomial_diagonal]
  simp [polynomialDiagonalValue, Fin.sum_univ_two, Finset.sum_erase_eq_sub]
  field_simp [h01, h10]
  ring

/-- At the admissible shifted Jacobi parameters a=b=0, θ=1, the
polynomial extension of the trace generator has value 4 at the origin, while
the literal expression has value 0. -/
lemma jacobi_two_trace_collision_mismatch :
    ∃ q : MvPolynomial (Fin 2) ℝ,
      (∀ x : Fin 2 → ℝ, Function.Injective x →
        jacobiGeneratorExpr 2 0 0 1
          (fun y => MvPolynomial.eval y (MvPolynomial.X 0 + MvPolynomial.X 1)) x =
          MvPolynomial.eval x q) ∧
      MvPolynomial.eval (0 : Fin 2 → ℝ) q ≠
        jacobiGeneratorExpr 2 0 0 1
          (fun y => MvPolynomial.eval y (MvPolynomial.X 0 + MvPolynomial.X 1)) 0 := by
  refine ⟨MvPolynomial.C 4 * (1 - MvPolynomial.X 0 - MvPolynomial.X 1), ?_, ?_⟩
  · intro x hx
    simpa only [map_mul, MvPolynomial.eval_C, map_sub, map_one, MvPolynomial.eval_X, mul_one] using
      jacobi_two_trace_injective 1 x hx
  · rw [jacobiGenerator_zero_at_origin]
    norm_num

end LaguerreGeneral.Internal
