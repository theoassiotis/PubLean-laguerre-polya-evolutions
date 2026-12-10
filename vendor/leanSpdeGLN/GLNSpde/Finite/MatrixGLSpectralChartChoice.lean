module

public import GLNSpde.Finite.MatrixGLSpectralChartFrame

/-! Actual sorted diagonalization supplies the frame needed by the proved
spectral Itô derivative contract. No unitary frame is supplied as an input. -/

@[expose] public section

open Matrix
open scoped BigOperators ContDiff
open MatrixBougerol.MultiplicativeCoordinates

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde

open Draft

/-- The checked ordered-spectrum conjugacy theorem supplies an actual
unitary diagonalizing matrix for any Hermitian matrix. -/
theorem exists_spectralChart_ordered_frame {n : ℕ} (A : ComplexMatrix n) (hA : A.IsHermitian) :
    ∃ U : ComplexMatrix n, (Uᴴ*U = 1 ∧ U*Uᴴ = 1) ∧
      U*A*Uᴴ = Matrix.diagonal (fun j => ((OV.MatrixModel.eigenvalues ⟨A,hA⟩).x j : ℂ)) := by
  let H : OV.MatrixModel.Hermitian n := ⟨A,hA⟩
  obtain ⟨U,hU⟩ := (OV.MatrixModel.eigenvalues_eq_iff_conjugate H
    (OV.MatrixModel.diagonal (OV.MatrixModel.eigenvalues H))).mp
    (by rw [OV.MatrixModel.eigenvalues_diagonal])
  refine ⟨U, ⟨?_,?_⟩, ?_⟩
  · exact Unitary.coe_star_mul_self U
  · simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self U
  · exact congrArg Subtype.val hU

/-- At every actual simple Gram spectrum there is a checked unitary frame
satisfying the full exact spectral derivative contract. -/
theorem exists_spectralChartEigenvalue_derivativesInFrameAt {n : ℕ} (M : ComplexMatrix n)
    (hs : Function.Injective (OV.MatrixModel.eigenvalues ⟨glLeftGram M, glLeftGram_isHermitian M⟩).x)
    (i : Fin n) :
    ∃ U : ComplexMatrix n,
      GLSpectralDerivativesInFrameAt (spectralChartEigenvalue i) M U
        (OV.MatrixModel.eigenvalues ⟨glLeftGram M, glLeftGram_isHermitian M⟩).x i
        (fderiv ℝ (spectralChartEigenvalue i) (coordinatesOfMatrix (glLeftGram M)))
        (fderiv ℝ (fderiv ℝ (spectralChartEigenvalue i)) (coordinatesOfMatrix (glLeftGram M))) := by
  obtain ⟨U,hU,hd⟩ := exists_spectralChart_ordered_frame (glLeftGram M) (glLeftGram_isHermitian M)
  refine ⟨U, spectralChartEigenvalue_derivativesInFrameAt M U hU _
    (OV.MatrixModel.eigenvalues ⟨glLeftGram M, glLeftGram_isHermitian M⟩).ordered hs ?_ i⟩
  rw [glLeftGram_leftMul, hd]

end GLNSpde
