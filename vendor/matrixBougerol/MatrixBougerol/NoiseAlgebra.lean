module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

/-!
# Algebra of the paper's complex matrix noise

These are finite-dimensional identities for deterministic matrices. They are
the coefficient contractions for real and imaginary Brownian coordinates of
variance `dt`. They do not construct Brownian motions or stochastic integrals.
-/

@[expose] public section

open Matrix
open scoped BigOperators

namespace MatrixBougerol
namespace NoiseAlgebra

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Real coordinate directions for `W = W_real + I W_imag`.
`false` is the real coordinate and `true` the imaginary coordinate. -/
def direction (a : n × n × Bool) : Matrix n n ℂ :=
  Matrix.single a.1 a.2.1 (if a.2.2 then Complex.I else 1)

/-- Cancellation of the real and imaginary contributions to `dW A dW`.
This cancellation holds for each matrix entry direction separately. -/
theorem direction_pair_no_conjugate (i j : n) (A : Matrix n n ℂ) :
    direction (i, j, true) * A * direction (i, j, true) +
      direction (i, j, false) * A * direction (i, j, false) = 0 := by
  simp only [direction, Bool.false_eq_true, ↓reduceIte, Matrix.single_mul_mul_single]
  rw [← Matrix.single_add]
  have hi : Complex.I * A j i * Complex.I = -(A j i) := by
    calc
      _ = Complex.I ^ 2 * A j i := by ring
      _ = _ := by rw [Complex.I_sq, neg_one_mul]
  simp only [hi, one_mul, mul_one, neg_add_cancel, Matrix.single_zero]

/-- The bilinear contraction vanishes, explaining the absence of a complex
Itô correction in the multiplicative inverse calculation. -/
theorem sum_direction_mul_mul (A : Matrix n n ℂ) :
    ∑ a : n × n × Bool, direction a * A * direction a = 0 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool,
    direction_pair_no_conjugate, Finset.sum_const_zero]

/-- The real and imaginary contributions to `dW A dW*` add. -/
theorem direction_pair_conjugate (i j : n) (A : Matrix n n ℂ) :
    direction (i, j, true) * A * (direction (i, j, true))ᴴ +
      direction (i, j, false) * A * (direction (i, j, false))ᴴ =
        Matrix.single i i (2 * A j j) := by
  simp only [direction, Bool.false_eq_true, ↓reduceIte, Matrix.conjTranspose_single,
    star_one, Matrix.single_mul_mul_single]
  rw [← Matrix.single_add]
  congr 1
  have hi : Complex.I * A j j * Complex.I = -(A j j) := by
    calc
      _ = Complex.I ^ 2 * A j j := by ring
      _ = _ := by rw [Complex.I_sq, neg_one_mul]
  simp [mul_neg, hi, two_mul]

/-- The contraction `dW A dW* = 2 tr(A) I dt`, with exactly the paper's
complex Brownian normalization. No Hermitian assumption on `A` is needed. -/
theorem sum_direction_mul_conjTranspose (A : Matrix n n ℂ) :
    ∑ a : n × n × Bool, direction a * A * (direction a)ᴴ =
      (2 * Matrix.trace A) • (1 : Matrix n n ℂ) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, direction_pair_conjugate]
  ext i j
  by_cases h : i = j
  · subst j
    simp [Matrix.sum_apply, Matrix.single, Matrix.trace, Finset.mul_sum]
  · have h' : ∀ x : n, ¬(x = i ∧ x = j) := fun _ hx => h (hx.1.symm.trans hx.2)
    simp [Matrix.sum_apply, Matrix.single, h, h']

end NoiseAlgebra
end MatrixBougerol
