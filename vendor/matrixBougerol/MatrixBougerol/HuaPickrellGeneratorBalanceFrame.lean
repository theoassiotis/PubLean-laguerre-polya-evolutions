module

public import MatrixBougerol.NoiseAlgebra
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.NoncommRing

/-! Exact Hermitian projected matrix-unit contractions for the candidate
Hua–Pickrell generator balance. These are deterministic coefficient identities;
no density gradient or diffusion invariance is asserted. -/

@[expose] public section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace MatrixBougerol.HuaPickrellGeneratorBalance

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Orthogonal Hermitian projection of the paper's variance-dt complex
matrix-unit directions, a redundant real HS Parseval frame. -/
noncomputable def hermitianFrame (a : n × n × Bool) : Matrix n n ℂ :=
  (1/2 : ℝ) • (NoiseAlgebra.direction a + (NoiseAlgebra.direction a)ᴴ)

omit [Fintype n] in
lemma hermitianFrame_isHermitian (a : n × n × Bool) : (hermitianFrame a).IsHermitian := by
  simp [hermitianFrame, Matrix.IsHermitian, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_add, add_comm]

lemma adjoint_pair_contraction (p q : n) (A : Matrix n n ℂ) :
    (NoiseAlgebra.direction (p,q,true))ᴴ * A * NoiseAlgebra.direction (p,q,true) +
      (NoiseAlgebra.direction (p,q,false))ᴴ * A * NoiseAlgebra.direction (p,q,false) =
      Matrix.single q q (2 * A p p) := by
  simp only [NoiseAlgebra.direction, Bool.false_eq_true, ↓reduceIte,
    Matrix.conjTranspose_single, star_one, Matrix.single_mul_mul_single]
  rw [← Matrix.single_add]
  congr 1
  simp only [Complex.star_def, Complex.conj_I]
  have hi : -Complex.I * A p p * Complex.I = A p p := by
    calc
      _ = -(Complex.I^2) * A p p := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  rw [hi]
  ring

lemma sum_adjoint_direction_mul (A : Matrix n n ℂ) :
    (∑ a : n × n × Bool, (NoiseAlgebra.direction a)ᴴ * A * NoiseAlgebra.direction a) =
      (2 * Matrix.trace A) • (1 : Matrix n n ℂ) := by
  calc
    _ = ∑ p : n, ∑ q : n, Matrix.single q q (2 * A p p) := by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, adjoint_pair_contraction]
    _ = ∑ p : n, ∑ q : n, Matrix.single p p (2 * A q q) := Finset.sum_comm
    _ = _ := by
      simpa only [Fintype.sum_prod_type, Fintype.sum_bool, NoiseAlgebra.direction_pair_conjugate] using
        NoiseAlgebra.sum_direction_mul_conjTranspose A

lemma sum_adjoint_bilinear_direction (A : Matrix n n ℂ) :
    (∑ a : n × n × Bool, (NoiseAlgebra.direction a)ᴴ * A * (NoiseAlgebra.direction a)ᴴ) = 0 := by
  have h := congrArg Matrix.conjTranspose (NoiseAlgebra.sum_direction_mul_mul Aᴴ)
  simpa only [Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero, Matrix.mul_assoc] using h

/-- Exact frame sandwich identity, valid even for non-Hermitian X. -/
theorem hermitianFrame_sandwich_sum (X : Matrix n n ℂ) :
    (∑ a : n × n × Bool, hermitianFrame a * X * hermitianFrame a) =
      Matrix.trace X • (1 : Matrix n n ℂ) := by
  have he (a : n × n × Bool) : hermitianFrame a * X * hermitianFrame a =
      (1/4 : ℝ) • ((NoiseAlgebra.direction a * X * NoiseAlgebra.direction a +
        NoiseAlgebra.direction a * X * (NoiseAlgebra.direction a)ᴴ) +
        ((NoiseAlgebra.direction a)ᴴ * X * NoiseAlgebra.direction a +
          (NoiseAlgebra.direction a)ᴴ * X * (NoiseAlgebra.direction a)ᴴ)) := by
    simp only [hermitianFrame, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.add_mul, Matrix.mul_add, smul_add]
    norm_num
    abel
  simp_rw [he]
  rw [← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    NoiseAlgebra.sum_direction_mul_mul, NoiseAlgebra.sum_direction_mul_conjTranspose,
    sum_adjoint_direction_mul, sum_adjoint_bilinear_direction, zero_add, add_zero]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Complex.real_smul, smul_eq_mul]
  norm_num
  ring

/-- The projected directions have total square N I in HS normalization. -/
theorem hermitianFrame_square_sum :
    (∑ a : n × n × Bool, hermitianFrame a * hermitianFrame a) =
      (Fintype.card n : ℂ) • (1 : Matrix n n ℂ) := by
  simpa only [Matrix.mul_one, Matrix.trace_one] using hermitianFrame_sandwich_sum (1 : Matrix n n ℂ)

/-- The paper's real and imaginary matrix units form the actual real HS
coordinate frame on all complex matrices. -/
lemma matrixUnit_real_parseval (A : Matrix n n ℂ) :
    (∑ a : n × n × Bool, (Matrix.trace ((NoiseAlgebra.direction a)ᴴ * A)).re • NoiseAlgebra.direction a) = A := by
  have ht (a : n × n × Bool) : (Matrix.trace ((NoiseAlgebra.direction a)ᴴ * A)).re =
      if a.2.2 then (A a.1 a.2.1).im else (A a.1 a.2.1).re := by
    rcases a with ⟨p,q,b⟩
    cases b <;> simp [NoiseAlgebra.direction, Matrix.conjTranspose_single, Matrix.trace_single_mul,
      Complex.mul_re]
  have hp (p q : n) : (A p q).im • NoiseAlgebra.direction (p,q,true) +
      (A p q).re • NoiseAlgebra.direction (p,q,false) = Matrix.single p q (A p q) := by
    simp only [NoiseAlgebra.direction, Bool.false_eq_true, ↓reduceIte, Matrix.smul_single]
    rw [← Matrix.single_add]
    congr 1
    apply Complex.ext <;> simp [Complex.real_smul]
  simp_rw [ht]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
  simp_rw [hp]
  exact Matrix.sum_sum_single _

/-- The Hermitian projection preserves the HS coefficient against a
Hermitian test matrix. -/
lemma hermitianFrame_trace_coefficient (H : Matrix n n ℂ) (hH : H.IsHermitian)
    (a : n × n × Bool) :
    (Matrix.trace (hermitianFrame a * H)).re =
      (Matrix.trace ((NoiseAlgebra.direction a)ᴴ * H)).re := by
  have hz : Matrix.trace (NoiseAlgebra.direction a * H) =
      star (Matrix.trace ((NoiseAlgebra.direction a)ᴴ * H)) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hH.eq, Matrix.trace_mul_comm]
  simp only [hermitianFrame, Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul,
    Matrix.trace_add, Complex.real_smul, hz, Complex.star_def]
  norm_num
  ring

/-- Actual real HS Parseval identity on the Hermitian subspace; no
orthonormality of the redundant family is incorrectly claimed. -/
theorem hermitianFrame_parseval (H : Matrix n n ℂ) (hH : H.IsHermitian) :
    (∑ a : n × n × Bool, (Matrix.trace (hermitianFrame a * H)).re • hermitianFrame a) = H := by
  simp_rw [hermitianFrame_trace_coefficient H hH]
  have he (a : n × n × Bool) :
      (Matrix.trace ((NoiseAlgebra.direction a)ᴴ * H)).re • hermitianFrame a =
      (1/2 : ℝ) • ((Matrix.trace ((NoiseAlgebra.direction a)ᴴ * H)).re • NoiseAlgebra.direction a +
        ((Matrix.trace ((NoiseAlgebra.direction a)ᴴ * H)).re • NoiseAlgebra.direction a)ᴴ) := by
    simp only [hermitianFrame, smul_add, smul_smul, Matrix.conjTranspose_smul, star_trivial]
    rw [mul_comm]
  simp_rw [he]
  rw [← Finset.smul_sum, Finset.sum_add_distrib, ← Matrix.conjTranspose_sum,
    matrixUnit_real_parseval H, hH.eq]
  rw [← two_smul ℝ H, smul_smul]
  norm_num

end MatrixBougerol.HuaPickrellGeneratorBalance
