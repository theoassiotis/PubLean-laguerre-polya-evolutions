module

public import MatrixBougerol.NoiseAlgebra
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Coefficient algebra for the multiplicative inverse

All matrices in this file are deterministic. The statements are algebraic
ingredients, not assertions that stochastic processes or their inverses exist.
-/

@[expose] public section

open Matrix
open scoped BigOperators

namespace MatrixBougerol
namespace InverseAlgebra

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The diffusion coefficient prescribed in the paper. -/
noncomputable def noiseScale : ℝ := 1 / Real.sqrt 2

theorem twice_noiseScale_sq : 2 * noiseScale ^ 2 = 1 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  dsimp [noiseScale]
  rw [div_pow, one_pow, hs]
  norm_num

omit [DecidableEq n] in
/-- The proposed inverse noise cancels in the first-order product coefficient. -/
theorem inverse_noise_product (M Q E : Matrix n n ℂ) (c : ℂ) :
    (c • (M * E)) * Q + M * ((-c) • (E * Q)) = 0 := by
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, neg_smul, add_neg_cancel]

omit [DecidableEq n] in
/-- The proposed inverse drift cancels in the first-order product coefficient. -/
theorem inverse_drift_product (M Q : Matrix n n ℂ) (ν : ℂ) :
    (ν • M) * Q + M * ((-ν) • Q) = 0 := by
  rw [Matrix.smul_mul, Matrix.mul_smul, neg_smul, add_neg_cancel]

/-- The full sum of the quadratic product coefficients is zero, by complex
real/imaginary cancellation. No commutation of `M`, `Q` or directions is used. -/
theorem inverse_quadratic_product (M Q : Matrix n n ℂ) (c : ℂ) :
    ∑ a : n × n × Bool,
      (c • (M * NoiseAlgebra.direction a)) *
        ((-c) • (NoiseAlgebra.direction a * Q)) = 0 := by
  have h (a : n × n × Bool) :
      (c • (M * NoiseAlgebra.direction a)) *
          ((-c) • (NoiseAlgebra.direction a * Q)) =
        (c * -c) • (M * (NoiseAlgebra.direction a *
          (1 : Matrix n n ℂ) * NoiseAlgebra.direction a) * Q) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one,
      Matrix.mul_assoc, neg_mul, mul_neg]
  simp_rw [h]
  rw [← Finset.smul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum,
    NoiseAlgebra.sum_direction_mul_mul, Matrix.mul_zero, Matrix.zero_mul, smul_zero]

/-- The `1/sqrt(2)` normalization turns the adjoint contraction into exactly
`tr(X) I`, the quadratic drift in Proposition 2.3. -/
theorem normalized_adjoint_contraction (X : Matrix n n ℂ) :
    ∑ a : n × n × Bool,
      (noiseScale • NoiseAlgebra.direction a) * X *
        (noiseScale • NoiseAlgebra.direction a)ᴴ =
      Matrix.trace X • (1 : Matrix n n ℂ) := by
  simp_rw [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]
  rw [← Finset.smul_sum, NoiseAlgebra.sum_direction_mul_conjTranspose]
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
  have hc : (noiseScale : ℂ) * noiseScale * 2 = 1 := by
    exact_mod_cast (show noiseScale * noiseScale * 2 = 1 from
      (by calc
        _ = 2 * noiseScale ^ 2 := by ring
        _ = 1 := twice_noiseScale_sq))
  calc
    _ = ((noiseScale : ℂ) * noiseScale * 2) * (Matrix.trace X * (1 : Matrix n n ℂ) i j) := by
      push_cast
      ring
    _ = _ := by rw [hc, one_mul]

end InverseAlgebra
end MatrixBougerol
