import ISDE.Finite.MatrixCoefficients
import CauchyMoments.HermitianMeasureInvariance

/-! Unitary conjugation for the drift and real Brownian driver directions
of (74) in arXiv:2408.00717v2. The orthogonality uses the real and imaginary
coordinates of every matrix entry with their standard variance. -/

open Finset Matrix

namespace ISDE.Finite

open CauchyMoments (hermitianConjugate hermitianConjugate_coe
  hermitianConjugationContinuousEquiv)
open MatrixBougerol.MultiplicativeCoordinates (coordinatesOfMatrix
  matrixOfCoordinates_coordinatesOfMatrix)

variable {N : ℕ}

/-- The pinned continuous real-linear equivalence acts by the literal
unitary conjugation on the Hermitian carrier. -/
theorem hermitianConjugationContinuousEquiv_apply (U : Matrix.unitaryGroup (Fin N) ℂ)
    (H : Hermitian N) :
    (hermitianConjugationContinuousEquiv U H : ComplexMatrix N) =
      (U : ComplexMatrix N) * (H : ComplexMatrix N) * (U : ComplexMatrix N)ᴴ := by
  rfl

private theorem trace_conjStarAlgAut (U : Matrix.unitaryGroup (Fin N) ℂ) (A : ComplexMatrix N) :
    Matrix.trace (Unitary.conjStarAlgAut ℝ (ComplexMatrix N) U A) = Matrix.trace A := by
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]

/-- The trace drift of (74) commutes with unitary conjugation. -/
theorem hermitianConjugate_matrixDrift (η : ℝ) (U : Matrix.unitaryGroup (Fin N) ℂ)
    (H : Hermitian N) :
    hermitianConjugate U (matrixDrift η H) = matrixDrift η (hermitianConjugate U H) := by
  let F := Unitary.conjStarAlgAut ℝ (ComplexMatrix N) U
  apply Subtype.ext
  change F (matrixDrift η H : ComplexMatrix N) =
    (matrixDrift η (hermitianConjugate U H) : ComplexMatrix N)
  rw [matrixDrift_coe, matrixDrift_coe, map_add, map_smul, map_smul, map_one]
  change _ = (-(η + N) / 2) • F (H : ComplexMatrix N) +
    ((1 + (Matrix.trace (F (H : ComplexMatrix N))).re) / 2 : ℝ) • (1 : ComplexMatrix N)
  rw [trace_conjStarAlgAut]

/-- The noise in (74) is covariant under simultaneous conjugation of the
matrix state and the complex noise direction. -/
theorem hermitianConjugate_matrixNoiseLinear (U : Matrix.unitaryGroup (Fin N) ℂ)
    (A : ComplexMatrix N) (H : Hermitian N) :
    hermitianConjugate U (matrixNoiseLinear A H) =
      matrixNoiseLinear (Unitary.conjStarAlgAut ℝ (ComplexMatrix N) U A) (hermitianConjugate U H) := by
  let F := Unitary.conjStarAlgAut ℝ (ComplexMatrix N) U
  apply Subtype.ext
  change F (matrixNoiseLinear A H : ComplexMatrix N) =
    (matrixNoiseLinear (F A) (hermitianConjugate U H) : ComplexMatrix N)
  rw [matrixNoiseLinear_coe, matrixNoiseLinear_coe, map_smul, map_add]
  simp only [← star_eq_conjTranspose, map_mul, map_star]
  rfl

/-- The real driver coordinate (a) of the conjugated matrix direction (u). -/
noncomputable def unitaryDriverCoefficient (U : Matrix.unitaryGroup (Fin N) ℂ)
    (a u : MatrixDriver N) : ℝ :=
  coordinatesOfMatrix (Unitary.conjStarAlgAut ℝ (ComplexMatrix N) U (matrixDirection u)) a

private theorem coordinate_dotProduct_eq_trace (A B : ComplexMatrix N) :
    (∑ a : MatrixDriver N, coordinatesOfMatrix A a * coordinatesOfMatrix B a) =
      (Matrix.trace (A * Bᴴ)).re := by
  change _ = (∑ i, ∑ j, A i j * star (B i j)).re
  simp [Fintype.sum_prod_type, coordinatesOfMatrix,
    Complex.re_sum, Complex.mul_re, add_comm]

private theorem coordinatesOfMatrix_direction (a u : MatrixDriver N) :
    coordinatesOfMatrix (matrixDirection u) a = if a = u then 1 else 0 := by
  rcases a with ⟨i, j, c⟩
  rcases u with ⟨p, q, b⟩
  by_cases hp : p = i <;> by_cases hq : q = j <;> cases c <;> cases b <;>
    simp [coordinatesOfMatrix, MatrixBougerol.NoiseAlgebra.direction, hp, hq,
      eq_comm (a := i), eq_comm (a := j)]

/-- The columns of the conjugation matrix in real driver coordinates are
orthonormal for the Euclidean dot product. -/
theorem sum_unitaryDriverCoefficient_mul_columns (U : Matrix.unitaryGroup (Fin N) ℂ)
    (a b : MatrixDriver N) :
    (∑ u : MatrixDriver N, unitaryDriverCoefficient U u a * unitaryDriverCoefficient U u b) =
      if a = b then 1 else 0 := by
  unfold unitaryDriverCoefficient
  rw [coordinate_dotProduct_eq_trace, ← star_eq_conjTranspose, ← map_star, ← map_mul,
    trace_conjStarAlgAut, star_eq_conjTranspose, ← coordinate_dotProduct_eq_trace]
  rw [Finset.sum_eq_single a]
  · simp [coordinatesOfMatrix_direction]
  · intro u _ h
    simp [coordinatesOfMatrix_direction, h]
  · simp

/-- The output real Brownian coordinates of unitary conjugation preserve
identity covariance, with the separate real and imaginary drivers of (74). -/
theorem sum_unitaryDriverCoefficient_mul (U : Matrix.unitaryGroup (Fin N) ℂ)
    (a b : MatrixDriver N) :
    (∑ u : MatrixDriver N, unitaryDriverCoefficient U a u * unitaryDriverCoefficient U b u) =
      if a = b then 1 else 0 := by
  let C : Matrix (MatrixDriver N) (MatrixDriver N) ℝ := unitaryDriverCoefficient U
  have hColumns : Cᵀ * C = 1 := by
    apply Matrix.ext
    intro i j
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
      sum_unitaryDriverCoefficient_mul_columns U i j
  have hRows : C * Cᵀ = 1 := mul_eq_one_comm.mp hColumns
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
    congrFun (congrFun hRows a) b

/-- Unit driver conjugation expands in the same real driver family used to
construct the original stochastic equation. -/
theorem sum_smul_unitaryDriverCoefficient (U : Matrix.unitaryGroup (Fin N) ℂ)
    (H : Hermitian N) (u : MatrixDriver N) :
    (∑ a : MatrixDriver N, unitaryDriverCoefficient U a u •
      matrixNoiseLinear (matrixDirection a) (hermitianConjugate U H)) =
      hermitianConjugate U (matrixNoiseLinear (matrixDirection u) H) := by
  rw [sum_smul_matrixNoiseLinear, hermitianConjugate_matrixNoiseLinear]
  change matrixNoiseLinear
      (MatrixBougerol.MultiplicativeCoordinates.matrixOfCoordinates (coordinatesOfMatrix
        (Unitary.conjStarAlgAut ℝ (ComplexMatrix N) U (matrixDirection u)))) (hermitianConjugate U H) = _
  rw [matrixOfCoordinates_coordinatesOfMatrix]

end ISDE.Finite
