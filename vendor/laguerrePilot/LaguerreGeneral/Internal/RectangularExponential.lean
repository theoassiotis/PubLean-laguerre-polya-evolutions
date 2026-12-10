module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.Tactic

public section

open scoped Matrix.Norms.Operator

namespace LaguerreGeneral.Internal

/-- A rectangular intertwiner transports every power of the two square operators. -/
lemma matrix_pow_intertwining {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℝ) (B : Matrix n n ℝ) (K : Matrix m n ℝ) (h : A * K = K * B) (k : ℕ) :
    A ^ k * K = K * B ^ k := by
  induction k with
  | zero => simp only [pow_zero, Matrix.one_mul, Matrix.mul_one]
  | succ k hk =>
    rw [pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, hk,
      Matrix.mul_assoc, ← pow_succ]

set_option backward.isDefEq.respectTransparency false in
/-- Finite-dimensional exponential intertwining permits different upper and
lower dimensions; it does not identify these exponentials with process kernels. -/
lemma matrix_exp_intertwining {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℝ) (B : Matrix n n ℝ) (K : Matrix m n ℝ) (h : A * K = K * B) (t : ℝ) :
    NormedSpace.exp (t • A) * K = K * NormedSpace.exp (t • B) := by
  have ht : (t • A) * K = K * (t • B) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, h]
  have hA := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)
  have hB := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • B)
  have hAK := hA.map (mulRightLinearMap m ℝ K).toAddMonoidHom
    (continuous_id.matrix_mul continuous_const)
  have hKB := hB.map (mulLeftLinearMap n ℝ K).toAddMonoidHom
    (continuous_const.matrix_mul continuous_id)
  have heq (k : ℕ) :
      ((k.factorial : ℝ)⁻¹ • (t • A) ^ k) * K = K * ((k.factorial : ℝ)⁻¹ • (t • B) ^ k) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, matrix_pow_intertwining _ _ _ ht]
  have hAK' : HasSum (fun k : ℕ => K * ((k.factorial : ℝ)⁻¹ • (t • B) ^ k))
      (NormedSpace.exp (t • A) * K) := by
    simpa only [LinearMap.toAddMonoidHom_coe, Function.comp_def, mulRightLinearMap_apply, heq] using hAK
  exact hAK'.unique (by
    simpa only [LinearMap.toAddMonoidHom_coe, Function.comp_def, mulLeftLinearMap_apply] using hKB)

end LaguerreGeneral.Internal
