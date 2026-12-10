module

public import GLNSpde.Finite.MatrixGLSpectralChartHessian
public import OV.HermitianOrbits

/-! Unitary transport of the actual simple sorted spectral chart. The
ordered eigenvalue is invariant under conjugation of every projected
Hermitian matrix, so this transports genuine derivatives and their Hessian
without changing either time or spectral normalization. -/

@[expose] public section

open Filter Set Matrix
open scoped BigOperators Topology ContDiff
open MatrixBougerol.MultiplicativeCoordinates

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde

open Draft

/-- Real linear change of full matrix coordinates under a fixed frame. -/
noncomputable def spectralChartConjugateLinear {n : ℕ} (U : ComplexMatrix n) :
    (MatrixDriver n → ℝ) →L[ℝ] (MatrixDriver n → ℝ) :=
  ({ toFun := fun z => coordinatesOfMatrix (U * matrixOfCoordinates z * Uᴴ)
     map_add' z w := by
       have hm : matrixOfCoordinates (z+w) = matrixOfCoordinates z + matrixOfCoordinates w := by
         ext i j
         apply Complex.ext <;> rfl
       rw [hm, Matrix.mul_add, Matrix.add_mul]
       ext ⟨i,j,b⟩
       cases b <;> simp [coordinatesOfMatrix]
     map_smul' r z := by
       have hm : matrixOfCoordinates (r • z) = r • matrixOfCoordinates z := by
         ext i j
         apply Complex.ext <;> simp [matrixOfCoordinates, Complex.real_smul]
       rw [hm, Matrix.mul_smul, Matrix.smul_mul]
       ext ⟨i,j,b⟩
       cases b <;> simp [coordinatesOfMatrix, Complex.real_smul] } :
    (MatrixDriver n → ℝ) →ₗ[ℝ] (MatrixDriver n → ℝ)).toContinuousLinearMap

@[simp] theorem spectralChartConjugateLinear_coordinates {n : ℕ}
    (U A : ComplexMatrix n) :
    spectralChartConjugateLinear U (coordinatesOfMatrix A) = coordinatesOfMatrix (U*A*Uᴴ) := by
  change coordinatesOfMatrix (U * matrixOfCoordinates (coordinatesOfMatrix A) * Uᴴ) = _
  rw [matrixOfCoordinates_coordinatesOfMatrix]

/-- Hermitian projection commutes exactly with the constant conjugation. -/
theorem spectralChartProjection_conjugateLinear {n : ℕ} (U : ComplexMatrix n)
    (z : MatrixDriver n → ℝ) :
    spectralChartProjection (spectralChartConjugateLinear U z) = U * spectralChartProjection z * Uᴴ := by
  change (1/2 : ℝ) • (matrixOfCoordinates (coordinatesOfMatrix (U * matrixOfCoordinates z * Uᴴ)) +
    (matrixOfCoordinates (coordinatesOfMatrix (U * matrixOfCoordinates z * Uᴴ)))ᴴ) = _
  rw [matrixOfCoordinates_coordinatesOfMatrix]
  simp [spectralChartProjection, Matrix.conjTranspose_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

/-- The globally ordered spectral coordinate is unchanged by any unitary
change of frame, including at collisions. -/
theorem spectralChartEigenvalue_conjugateLinear {n : ℕ} (U : ComplexMatrix n)
    (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1) (i : Fin n) (z : MatrixDriver n → ℝ) :
    spectralChartEigenvalue i (spectralChartConjugateLinear U z) = spectralChartEigenvalue i z := by
  have hc : (spectralChartHermitian (spectralChartConjugateLinear U z)).val.charpoly =
      (spectralChartHermitian z).val.charpoly := by
    change (spectralChartProjection (spectralChartConjugateLinear U z)).charpoly =
      (spectralChartProjection z).charpoly
    rw [spectralChartProjection_conjugateLinear, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      hU.1, Matrix.one_mul]
  exact congrFun (congrArg OV.Tuple.x (OV.MatrixModel.eigenvalues_eq_of_charpoly_eq hc)) i

/-- Smoothness at any Hermitian matrix with a displayed simple diagonalizing
unitary, for the actual globally ordered spectral coordinate. -/
theorem contDiffAt_spectralChartEigenvalue_in_frame {n : ℕ} (A U : ComplexMatrix n)
    (hA : A.IsHermitian) (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1)
    (x : Fin n → ℝ) (hx : Antitone x) (hs : Function.Injective x)
    (hdiag : U*A*Uᴴ = Matrix.diagonal fun j => (x j : ℂ)) (i : Fin n) :
    ContDiffAt ℝ ∞ (spectralChartEigenvalue i) (coordinatesOfMatrix A) := by
  have hb : ContDiffAt ℝ ∞ (spectralChartEigenvalue i)
      (spectralChartConjugateLinear U (coordinatesOfMatrix A)) := by
    rw [spectralChartConjugateLinear_coordinates, hdiag]
    exact contDiffAt_spectralChartEigenvalue_real_diagonal x hx hs i
  have hh := hb.comp (coordinatesOfMatrix A) (spectralChartConjugateLinear U).contDiff.contDiffAt
  convert hh using 1
  funext z
  exact (spectralChartEigenvalue_conjugateLinear U hU i z).symm

/-- Exact genuine first derivative in a displayed eigenbasis. -/
theorem spectralChartEigenvalue_gradient_in_frame {n : ℕ} (A U : ComplexMatrix n)
    (hA : A.IsHermitian) (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1)
    (x : Fin n → ℝ) (hx : Antitone x) (hs : Function.Injective x)
    (hdiag : U*A*Uᴴ = Matrix.diagonal fun j => (x j : ℂ)) (i : Fin n)
    (V : ComplexMatrix n) (hV : V.IsHermitian) :
    fderiv ℝ (spectralChartEigenvalue i) (coordinatesOfMatrix A) (coordinatesOfMatrix V) =
      ((U*V*Uᴴ) i i).re := by
  let z := coordinatesOfMatrix A
  let L := spectralChartConjugateLinear U
  have hbc : ContDiffAt ℝ ∞ (spectralChartEigenvalue i) (L z) := by
    dsimp only [L, z]
    rw [spectralChartConjugateLinear_coordinates, hdiag]
    exact contDiffAt_spectralChartEigenvalue_real_diagonal x hx hs i
  have hb := (hbc.differentiableAt (by simp)).hasFDerivAt
  have hh := hb.comp z L.hasFDerivAt
  have he : (spectralChartEigenvalue i ∘ L) = spectralChartEigenvalue i :=
    funext (spectralChartEigenvalue_conjugateLinear U hU i)
  rw [he] at hh
  rw [hh.fderiv, ContinuousLinearMap.comp_apply,
    spectralChartConjugateLinear_coordinates U V,
    spectralChartConjugateLinear_coordinates U A, hdiag]
  apply spectralChartEigenvalue_gradient_diagonal x hx hs i
  change (U*V*Uᴴ)ᴴ = _
  simp [Matrix.conjTranspose_mul, hV.eq, Matrix.mul_assoc]

/-- Exact genuine Hessian in a displayed eigenbasis. -/
theorem spectralChartEigenvalue_hessian_in_frame {n : ℕ} (A U : ComplexMatrix n)
    (hA : A.IsHermitian) (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1)
    (x : Fin n → ℝ) (hx : Antitone x) (hs : Function.Injective x)
    (hdiag : U*A*Uᴴ = Matrix.diagonal fun j => (x j : ℂ)) (i : Fin n)
    (V : ComplexMatrix n) (hV : V.IsHermitian) :
    fderiv ℝ (fderiv ℝ (spectralChartEigenvalue i)) (coordinatesOfMatrix A)
        (coordinatesOfMatrix V) (coordinatesOfMatrix V) =
      2 * ∑ j ∈ Finset.univ.erase i,
        ((U*V*Uᴴ) i j * (U*V*Uᴴ) j i).re / (x i-x j) := by
  let z := coordinatesOfMatrix A
  let v := coordinatesOfMatrix V
  let L := spectralChartConjugateLinear U
  have hb := contDiffAt_spectralChartEigenvalue_in_frame A U hA hU x hx hs hdiag i
  have hd := contDiffAt_spectralChartEigenvalue_real_diagonal x hx hs i
  have hl : (fun t : ℝ => spectralChartEigenvalue i (z + t • v)) =
      (fun t => spectralChartEigenvalue i (coordinatesOfMatrix (Matrix.diagonal fun j => (x j : ℂ)) +
        t • coordinatesOfMatrix (U*V*Uᴴ))) := by
    funext t
    rw [← spectralChartEigenvalue_conjugateLinear U hU i (z+t•v), map_add, map_smul,
      spectralChartConjugateLinear_coordinates U A,
      spectralChartConjugateLinear_coordinates U V, hdiag]
  rw [← spectralChart_line_second_deriv _ z v hb, hl,
    spectralChart_line_second_deriv _ _ _ hd]
  apply spectralChartEigenvalue_hessian_diagonal x hx hs i
  change (U*V*Uᴴ)ᴴ = _
  simp [Matrix.conjTranspose_mul, hV.eq, Matrix.mul_assoc]

/-- The complete actual spectral derivative contract at a Gram matrix in a
displayed simple ordered eigenbasis, with all derivative fields proved. -/
theorem spectralChartEigenvalue_derivativesInFrameAt {n : ℕ} (M U : ComplexMatrix n)
    (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1) (x : Fin n → ℝ)
    (hx : Antitone x) (hs : Function.Injective x)
    (hdiag : glLeftGram (U*M) = Matrix.diagonal fun j => (x j : ℂ)) (i : Fin n) :
    GLSpectralDerivativesInFrameAt (spectralChartEigenvalue i) M U x i
      (fderiv ℝ (spectralChartEigenvalue i) (coordinatesOfMatrix (glLeftGram M)))
      (fderiv ℝ (fderiv ℝ (spectralChartEigenvalue i)) (coordinatesOfMatrix (glLeftGram M))) := by
  have hdiag' : U * glLeftGram M * Uᴴ = Matrix.diagonal fun j => (x j : ℂ) := by
    rw [← glLeftGram_leftMul, hdiag]
  have hc := contDiffAt_spectralChartEigenvalue_in_frame (glLeftGram M) U
    (glLeftGram_isHermitian M) hU x hx hs hdiag' i
  exact {
    unitary := hU
    diagonal := hdiag
    simple := hs
    value := by
      rw [← spectralChartEigenvalue_conjugateLinear U hU,
        spectralChartConjugateLinear_coordinates, hdiag']
      exact spectralChartEigenvalue_real_diagonal x hx i
    first := (hc.differentiableAt (by simp)).hasFDerivAt
    second := ((hc.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
    gradient := spectralChartEigenvalue_gradient_in_frame (glLeftGram M) U
      (glLeftGram_isHermitian M) hU x hx hs hdiag' i
    hessian := spectralChartEigenvalue_hessian_in_frame (glLeftGram M) U
      (glLeftGram_isHermitian M) hU x hx hs hdiag' i }

end GLNSpde
