import CauchyMoments.HermitianCoordinates
import MatrixBougerol.MultiplicativeCoordinates
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Real-linear structure of the Hermitian matrix equation (74) in
arXiv:2408.00717v2. The real and imaginary matrix directions are kept separate. -/

open Matrix

namespace ISDE.Finite

abbrev ComplexMatrix (N : ℕ) := Matrix (Fin N) (Fin N) ℂ

abbrev Hermitian (N : ℕ) := CauchyMoments.HermitianMatrix N

private noncomputable def includeHermitian {N : ℕ} : Hermitian N →ₗ[ℝ] ComplexMatrix N :=
  (selfAdjoint.submodule ℝ (ComplexMatrix N)).subtype

private def hermitianId (N : ℕ) : Hermitian N :=
  ⟨1, IsSelfAdjoint.one (ComplexMatrix N)⟩

private noncomputable def realTrace {N : ℕ} : Hermitian N →ₗ[ℝ] ℝ :=
  Complex.reLm.comp ((traceLinearMap (Fin N) ℝ ℂ).comp includeHermitian)

private theorem trace_im_eq_zero {N : ℕ} (H : Hermitian N) :
    (trace (H : ComplexMatrix N)).im = 0 := by
  unfold trace
  rw [Complex.im_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h := CauchyMoments.HermitianMatrix.diagonal_real H i
  simpa using (congrArg Complex.im h).symm

/-- The affine drift from (74), with its linear part separated from immigration. -/
noncomputable def matrixDriftLinear (η : ℝ) (N : ℕ) : Hermitian N →ₗ[ℝ] Hermitian N :=
  (-(η + N) / 2) • LinearMap.id + (1 / 2 : ℝ) • realTrace.smulRight (hermitianId N)

noncomputable def matrixImmigration (N : ℕ) : Hermitian N :=
  (1 / 2 : ℝ) • hermitianId N

noncomputable def matrixDrift (η : ℝ) {N : ℕ} (H : Hermitian N) : Hermitian N :=
  matrixDriftLinear η N H + matrixImmigration N

theorem matrixDrift_coe (η : ℝ) {N : ℕ} (H : Hermitian N) :
    (matrixDrift η H : ComplexMatrix N) =
      (-(η + N) / 2) • (H : ComplexMatrix N) +
        ((1 + (trace (H : ComplexMatrix N)).re) / 2 : ℝ) • (1 : ComplexMatrix N) := by
  change (-(η + N) / 2) • (H : ComplexMatrix N) +
      (1 / 2 : ℝ) • ((trace (H : ComplexMatrix N)).re • (1 : ComplexMatrix N)) +
      (1 / 2 : ℝ) • (1 : ComplexMatrix N) = _
  rw [smul_smul, add_assoc, ← add_smul]
  congr 2
  ring

theorem matrixDrift_eq_source (η : ℝ) {N : ℕ} (H : Hermitian N) :
    (matrixDrift η H : ComplexMatrix N) =
      (-(↑η + N) / 2 : ℂ) • (H : ComplexMatrix N) +
        ((1 + trace (H : ComplexMatrix N)) / 2 : ℂ) • (1 : ComplexMatrix N) := by
  have htrace : trace (H : ComplexMatrix N) = ((trace (H : ComplexMatrix N)).re : ℂ) := by
    apply Complex.ext
    · rfl
    · exact trace_im_eq_zero H
  rw [matrixDrift_coe]
  nth_rw 2 [htrace]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  push_cast
  rfl

/-- For a matrix direction `A`, the diffusion coefficient is the self-adjoint
part of `A * H` on the Hermitian subspace. -/
noncomputable def matrixNoiseLinear {N : ℕ} (A : ComplexMatrix N) :
    Hermitian N →ₗ[ℝ] Hermitian N :=
  letI := invertibleOfNonzero (by norm_num : (2 : ℝ) ≠ 0)
  (selfAdjointPart ℝ).comp ((mulLeftLinearMap (Fin N) ℝ A).comp includeHermitian)

theorem matrixNoiseLinear_coe {N : ℕ} (A : ComplexMatrix N) (H : Hermitian N) :
    (matrixNoiseLinear A H : ComplexMatrix N) =
      (1 / 2 : ℝ) • (A * (H : ComplexMatrix N) + (H : ComplexMatrix N) * Aᴴ) := by
  letI := invertibleOfNonzero (by norm_num : (2 : ℝ) ≠ 0)
  change (⅟ (2 : ℝ)) • (A * (H : ComplexMatrix N) + star (A * (H : ComplexMatrix N))) = _
  rw [star_mul, H.property.star_eq, invOf_eq_inv, one_div]
  rfl

/-- A real Brownian driver for each real and imaginary part of each entry.
The Boolean convention is the one used by Matrix Bougerol. -/
abbrev MatrixDriver (N : ℕ) := Fin N × Fin N × Bool

abbrev matrixDirection {N : ℕ} (u : MatrixDriver N) : ComplexMatrix N :=
  MatrixBougerol.NoiseAlgebra.direction u

abbrev matrixFromDrivers {N : ℕ} (w : MatrixDriver N → ℝ) : ComplexMatrix N :=
  MatrixBougerol.MultiplicativeCoordinates.matrixOfCoordinates w

theorem sum_smul_matrixDirection {N : ℕ} (w : MatrixDriver N → ℝ) :
    (∑ u, w u • matrixDirection u) = matrixFromDrivers w := by
  ext i j
  simp only [MatrixBougerol.MultiplicativeCoordinates.matrixOfCoordinates,
    MatrixBougerol.NoiseAlgebra.direction, Matrix.sum_apply, Matrix.smul_apply]
  simp [Fintype.sum_prod_type, Matrix.single_apply, ite_and]
  apply Complex.ext <;> simp

private noncomputable def matrixNoiseAt {N : ℕ} (H : Hermitian N) :
    ComplexMatrix N →ₗ[ℝ] Hermitian N :=
  letI := invertibleOfNonzero (by norm_num : (2 : ℝ) ≠ 0)
  (selfAdjointPart ℝ).comp (mulRightLinearMap (Fin N) ℝ (H : ComplexMatrix N))

theorem sum_smul_matrixNoiseLinear {N : ℕ} (w : MatrixDriver N → ℝ) (H : Hermitian N) :
    (∑ u, w u • matrixNoiseLinear (matrixDirection u) H) =
      matrixNoiseLinear (matrixFromDrivers w) H := by
  change (∑ u, w u • matrixNoiseAt H (matrixDirection u)) =
    matrixNoiseAt H (matrixFromDrivers w)
  simp_rw [← map_smul]
  rw [← map_sum, sum_smul_matrixDirection]

end ISDE.Finite
