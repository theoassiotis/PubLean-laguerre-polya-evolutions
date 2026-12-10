import ISDE.Finite.MatrixCoefficients
import ISDE.Finite.VandermondeTransform

/-! Diagonal coefficient contractions for the Hermitian equation (74) and
the eigenvalue drift in Lemma 3.3 of arXiv:2408.00717v2. -/

open Finset Matrix

namespace ISDE.Finite

open CauchyMoments (hermitianDiagonal)
open MatrixBougerol.NoiseAlgebra (direction)

variable {N : ℕ}

/-- On a real diagonal matrix the two noise terms multiply the column and
row eigenvalues, respectively. -/
theorem matrixNoise_diagonal_apply (x : Fin N → ℝ) (u : MatrixDriver N) (i j : Fin N) :
    (matrixNoiseLinear (matrixDirection u) (hermitianDiagonal x) : ComplexMatrix N) i j =
      (1 / 2 : ℝ) • (matrixDirection u i j * (x j : ℂ) +
        (x i : ℂ) * star (matrixDirection u j i)) := by
  rw [matrixNoiseLinear_coe]
  simp only [hermitianDiagonal, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Matrix.conjTranspose_apply]

/-- A diagonal entry sees exactly the real driver at that entry. -/
theorem matrixNoiseDiagonal_re (x : Fin N → ℝ) (u : MatrixDriver N) (i : Fin N) :
    ((matrixNoiseLinear (matrixDirection u) (hermitianDiagonal x) : ComplexMatrix N) i i).re =
      if u = (i, i, false) then x i else 0 := by
  rw [matrixNoise_diagonal_apply]
  rcases u with ⟨a, b, c⟩
  by_cases ha : a = i <;> by_cases hb : b = i <;> cases c <;>
    simp [direction, ha, hb, Complex.mul_re, Complex.add_re]; ring

/-- The eigenvalue noise variance at index `i` is the square of that
eigenvalue, with the Brownian normalization of (74). -/
theorem sum_matrixNoiseDiagonal_re_sq (x : Fin N → ℝ) (i : Fin N) :
    (∑ u : MatrixDriver N,
      ((matrixNoiseLinear (matrixDirection u) (hermitianDiagonal x) : ComplexMatrix N) i i).re ^ 2) =
      (x i) ^ 2 := by
  simp [matrixNoiseDiagonal_re, apply_ite (fun a : ℝ => a ^ 2)]

/-- Distinct diagonal entries have zero Brownian covariance. -/
theorem sum_matrixNoiseDiagonal_re_mul (x : Fin N → ℝ) (i j : Fin N) (hij : i ≠ j) :
    (∑ u : MatrixDriver N,
      ((matrixNoiseLinear (matrixDirection u) (hermitianDiagonal x) : ComplexMatrix N) i i).re *
        ((matrixNoiseLinear (matrixDirection u) (hermitianDiagonal x) : ComplexMatrix N) j j).re) =
      0 := by
  apply Finset.sum_eq_zero
  intro u _
  simp only [matrixNoiseDiagonal_re]
  by_cases hu : u = (i, i, false)
  · subst u
    simp [hij]
  · simp [hu]

private theorem matrixNoiseOffDiagonal_norm_sq (x : Fin N → ℝ) (u : MatrixDriver N)
    (i j : Fin N) (hij : i ≠ j) :
    ‖(matrixNoiseLinear (matrixDirection u) (hermitianDiagonal x) : ComplexMatrix N) i j‖ ^ 2 =
      (if u.1 = i ∧ u.2.1 = j then (x j) ^ 2 / 4 else 0) +
      (if u.1 = j ∧ u.2.1 = i then (x i) ^ 2 / 4 else 0) := by
  rw [matrixNoise_diagonal_apply, Complex.sq_norm, Complex.real_smul, Complex.normSq_mul,
    Complex.normSq_ofReal]
  rcases u with ⟨a, b, c⟩
  by_cases hf : a = i ∧ b = j
  · rcases hf with ⟨rfl, rfl⟩
    cases c <;> simp [direction, hij, Complex.normSq] <;> ring
  · by_cases hr : a = j ∧ b = i
    · rcases hr with ⟨rfl, rfl⟩
      cases c <;> simp [direction, hij, Complex.normSq] <;> ring
    · simp [direction, hf, hr]

/-- The two real and two imaginary off-diagonal directions give the exact
second-order correction numerator from Lemma 3.3. -/
theorem sum_matrixNoiseOffDiagonal_norm_sq (x : Fin N → ℝ) (i j : Fin N) (hij : i ≠ j) :
    (∑ u : MatrixDriver N,
      ‖(matrixNoiseLinear (matrixDirection u) (hermitianDiagonal x) : ComplexMatrix N) i j‖ ^ 2) =
      ((x i) ^ 2 + (x j) ^ 2) / 2 := by
  simp only [matrixNoiseOffDiagonal_norm_sq x _ i j hij, Finset.sum_add_distrib,
    Fintype.sum_prod_type, Fintype.sum_bool, ← ite_add_zero, ite_and,
    Finset.sum_ite_irrel, Finset.sum_ite_eq', mem_univ, ite_true, Finset.sum_const_zero]
  ring

/-- The first-order drift in the diagonal frame is the corresponding
diagonal entry of the trace-dependent matrix drift in (74). -/
theorem matrixDrift_diagonal_re (η : ℝ) (x : Fin N → ℝ) (i : Fin N) :
    ((matrixDrift η (hermitianDiagonal x) : ComplexMatrix N) i i).re =
      -(η + (N : ℝ)) / 2 * x i + (1 + ∑ j, x j) / 2 := by
  rw [matrixDrift_coe]
  simp [hermitianDiagonal, Matrix.add_apply, Matrix.smul_apply, Complex.add_re, Matrix.trace, Complex.re_sum]

private theorem offDiagonalCorrection_eq (x : Fin N → ℝ) (hx : Function.Injective x)
    (i j : Fin N) (hij : i ≠ j) :
    (((x i) ^ 2 + (x j) ^ 2) / 2) / (x i - x j) =
      ISDE.interaction x i j + (x i - x j) / 2 := by
  have hden : x i - x j ≠ 0 := sub_ne_zero.mpr (hx.ne hij)
  rw [ISDE.interaction, ite_eq_right hij.symm]
  field_simp
  ring

/-- The matrix diagonal drift and the eigenvalue Itô correction together
give exactly the unscaled interaction drift in (4). -/
theorem matrixEigenvalueDrift_eq_unscaledInteractingDrift (η : ℝ) (x : Fin N → ℝ)
    (hx : Function.Injective x) (i : Fin N) :
    ((matrixDrift η (hermitianDiagonal x) : ComplexMatrix N) i i).re +
      (∑ j ∈ univ.erase i,
        (∑ u : MatrixDriver N,
          ‖(matrixNoiseLinear (matrixDirection u) (hermitianDiagonal x) : ComplexMatrix N) i j‖ ^ 2) /
            (x i - x j)) = unscaledInteractingDrift η x i := by
  rw [matrixDrift_diagonal_re]
  have hsum :
      (∑ j ∈ univ.erase i,
        (∑ u : MatrixDriver N,
          ‖(matrixNoiseLinear (matrixDirection u) (hermitianDiagonal x) : ComplexMatrix N) i j‖ ^ 2) /
            (x i - x j)) =
        ∑ j ∈ univ.erase i, (ISDE.interaction x i j + (x i - x j) / 2) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    rw [sum_matrixNoiseOffDiagonal_norm_sq x i j hij, offDiagonalCorrection_eq x hx i j hij]
  rw [hsum]
  have hdiag : ISDE.interaction x i i + (x i - x i) / 2 = 0 := by
    simp [ISDE.interaction]
  have hfull : (∑ j ∈ univ.erase i, (ISDE.interaction x i j + (x i - x j) / 2)) =
      ∑ j, (ISDE.interaction x i j + (x i - x j) / 2) := by
    simpa only [hdiag, add_zero] using sum_erase_add univ
      (fun j => ISDE.interaction x i j + (x i - x j) / 2) (mem_univ i)
  rw [hfull, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, unscaledInteractingDrift]
  ring

end ISDE.Finite
