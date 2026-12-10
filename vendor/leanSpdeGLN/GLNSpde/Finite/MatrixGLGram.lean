module

public import GLNSpde.Draft.MatrixModel
public import MatrixBougerol.NoiseAlgebra
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Ring

/-! Finite coefficient calculations for the left Gram process of (3),
with real and imaginary Brownian entries each of variance equal to time.
The edge time change and exponential factor give the drift and bilinear
entry covariation used for (7) and consistency under corners. -/

@[expose] public section

open Matrix
open scoped BigOperators Matrix

namespace GLNSpde

open Draft MatrixBougerol.NoiseAlgebra

/-- The left Gram matrix retains principal-corner consistency. -/
noncomputable def glLeftGram {n : ℕ} (Y : ComplexMatrix n) : ComplexMatrix n := Y * Yᴴ

/-- Diffusion in the actual matrix equation (3). -/
noncomputable def glMatrixDiffusion {n : ℕ} (a : MatrixDriver n) (Y : ComplexMatrix n) : ComplexMatrix n :=
  Y * direction a

/-- Diffusion of the left Gram matrix before the edge time change. -/
noncomputable def glLeftGramDiffusion {n : ℕ} (a : MatrixDriver n) (Y : ComplexMatrix n) : ComplexMatrix n :=
  Y * (direction a + (direction a)ᴴ) * Yᴴ

/-- The quadratic part of the product rule for the left Gram matrix is
exactly twice the rank times the left Gram matrix. -/
theorem glLeftGram_quadratic_drift {n : ℕ} (Y : ComplexMatrix n) :
    (∑ a : MatrixDriver n, glMatrixDiffusion a Y * (glMatrixDiffusion a Y)ᴴ) =
      (2 * (n : ℂ)) • glLeftGram Y := by
  have he (a : MatrixDriver n) :
      glMatrixDiffusion a Y * (glMatrixDiffusion a Y)ᴴ = Y * (direction a * (direction a)ᴴ) * Yᴴ := by
    simp only [glMatrixDiffusion, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  simp_rw [he]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum]
  have h := sum_direction_mul_conjTranspose (1 : ComplexMatrix n)
  simp only [Matrix.mul_one, Matrix.trace_one, Fintype.card_fin] at h
  rw [h, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rfl

/-- Full drift of the left Gram matrix under (3), before edge scaling. -/
theorem glLeftGram_drift {n : ℕ} (θ : ℝ) (Y : ComplexMatrix n) :
    Y * ((θ : ℂ) • Y)ᴴ + ((θ : ℂ) • Y) * Yᴴ +
      (∑ a : MatrixDriver n, glMatrixDiffusion a Y * (glMatrixDiffusion a Y)ᴴ) =
        (2 * (θ : ℂ) + 2 * (n : ℂ)) • glLeftGram Y := by
  rw [glLeftGram_quadratic_drift]
  simp only [glLeftGram, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.mul_smul, Matrix.smul_mul, ← add_smul]
  congr 1
  ring

private theorem glLeftGramDiffusion_false {n : ℕ} (Y : ComplexMatrix n) (p q i j : Fin n) :
    glLeftGramDiffusion (p,q,false) Y i j =
      Y i p * star (Y j q) + Y i q * star (Y j p) := by
  simp only [glLeftGramDiffusion, direction, Bool.false_eq_true, ↓reduceIte, Matrix.mul_add,
    Matrix.add_mul, Matrix.add_apply, Matrix.conjTranspose_single, star_one]
  simp [Matrix.mul_apply, Matrix.single, Matrix.conjTranspose_apply, eq_comm, ite_and]

private theorem glLeftGramDiffusion_true {n : ℕ} (Y : ComplexMatrix n) (p q i j : Fin n) :
    glLeftGramDiffusion (p,q,true) Y i j =
      Complex.I * (Y i p * star (Y j q) - Y i q * star (Y j p)) := by
  simp only [glLeftGramDiffusion, direction, ↓reduceIte, Matrix.mul_add,
    Matrix.add_mul, Matrix.add_apply, Matrix.conjTranspose_single]
  simp only [Matrix.mul_apply, Matrix.single, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.conj_I]
  simp [eq_comm, ite_and]
  ring

/-- The unconjugated complex entry bracket of the left Gram process.
It applies at every matrix, including singular matrices and repeated spectra. -/
theorem glLeftGram_bilinear_covariation {n : ℕ} (Y : ComplexMatrix n) (i j k l : Fin n) :
    (∑ a : MatrixDriver n, glLeftGramDiffusion a Y i j * glLeftGramDiffusion a Y k l) =
      4 * glLeftGram Y i l * glLeftGram Y k j := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  have hpq (p q : Fin n) :
      glLeftGramDiffusion (p,q,true) Y i j * glLeftGramDiffusion (p,q,true) Y k l +
      glLeftGramDiffusion (p,q,false) Y i j * glLeftGramDiffusion (p,q,false) Y k l =
        2 * (Y i p * star (Y l p)) * (Y k q * star (Y j q)) +
          2 * (Y i q * star (Y l q)) * (Y k p * star (Y j p)) := by
    rw [glLeftGramDiffusion_false, glLeftGramDiffusion_false,
      glLeftGramDiffusion_true, glLeftGramDiffusion_true]
    have hI := Complex.I_mul_I
    calc
      _ = (Complex.I * Complex.I) *
          ((Y i p * star (Y j q) - Y i q * star (Y j p)) *
            (Y k p * star (Y l q) - Y k q * star (Y l p))) +
          (Y i p * star (Y j q) + Y i q * star (Y j p)) *
            (Y k p * star (Y l q) + Y k q * star (Y l p)) := by ring
      _ = _ := by rw [hI]; ring
  simp_rw [hpq, Finset.sum_add_distrib]
  have hswap : (∑ p : Fin n, ∑ q : Fin n, 2 * (Y i q * star (Y l q)) * (Y k p * star (Y j p))) =
      ∑ p : Fin n, ∑ q : Fin n, 2 * (Y i p * star (Y l p)) * (Y k q * star (Y j q)) := Finset.sum_comm
  rw [hswap]
  simp only [glLeftGram, Matrix.mul_apply, Matrix.conjTranspose_apply]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring

/-- Time division by four and multiplication by exp(-Nt/2) leave exactly
θ/2 times the scaled Gram as the drift. -/
theorem glLeftGram_edge_drift (θ : ℝ) (n : ℕ) (R : ComplexMatrix n) :
    (1 / 4 : ℂ) • ((2 * (θ : ℂ) + 2 * (n : ℂ)) • R) -
      ((n : ℂ) / 2) • R = ((θ : ℂ) / 2) • R := by
  rw [smul_smul, ← sub_smul]
  congr 1
  ring

/-- The same time change gives the entry contraction R_il R_kj. -/
theorem glLeftGram_edge_covariation {n : ℕ} (Y : ComplexMatrix n) (i j k l : Fin n) :
    (1 / 4 : ℂ) * (∑ a : MatrixDriver n,
      glLeftGramDiffusion a Y i j * glLeftGramDiffusion a Y k l) =
      glLeftGram Y i l * glLeftGram Y k j := by
  rw [glLeftGram_bilinear_covariation]
  ring

end GLNSpde
