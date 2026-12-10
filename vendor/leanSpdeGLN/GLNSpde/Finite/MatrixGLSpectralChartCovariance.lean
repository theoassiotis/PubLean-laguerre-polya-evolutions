module

public import GLNSpde.Finite.MatrixGLSpectralChartGerm

/-! The exact covariance contraction of genuine spectral cutoff gradients.
It includes the precise one-quarter factor of the edge time change. -/

@[expose] public section

open Filter Set Matrix
open scoped BigOperators Topology ContDiff
open MatrixBougerol.MultiplicativeCoordinates

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde

open Draft

/-- Actual spectral cutoff gradients have precisely the covariance
normalization required by source (7), including mixed coordinates. -/
theorem spectralChart_cutoff_edge_covariance {n : ℕ} (M : ComplexMatrix n)
    (hs : Function.Injective (glMatrix_sortedGram M).1) (i j : Fin n)
    (g h : (MatrixDriver n → ℝ) → ℝ)
    (hg : g =ᶠ[𝓝 (coordinatesOfMatrix (glLeftGram M))] spectralChartEigenvalue i)
    (hh : h =ᶠ[𝓝 (coordinatesOfMatrix (glLeftGram M))] spectralChartEigenvalue j) :
    (1/4 : ℝ) * (∑ a : MatrixDriver n,
      fderiv ℝ g (coordinatesOfMatrix (glLeftGram M)) (coordinatesOfMatrix (glLeftGramDiffusion a M)) *
      fderiv ℝ h (coordinatesOfMatrix (glLeftGram M)) (coordinatesOfMatrix (glLeftGramDiffusion a M))) =
        if i = j then ((glMatrix_sortedGram M).1 i)^2 else 0 := by
  obtain ⟨U,hU,hd⟩ := exists_spectralChart_ordered_frame (glLeftGram M) (glLeftGram_isHermitian M)
  have hd' : glLeftGram (U*M) = Matrix.diagonal (fun k => ((glMatrix_sortedGram M).1 k : ℂ)) := by
    rw [glLeftGram_leftMul]
    exact hd
  have hi := (spectralChartEigenvalue_derivativesInFrameAt M U hU (glMatrix_sortedGram M).1
    (glMatrix_sortedGram M).2.1 hs hd' i).congr_of_eventuallyEq hg
  have hj := (spectralChartEigenvalue_derivativesInFrameAt M U hU (glMatrix_sortedGram M).1
    (glMatrix_sortedGram M).2.1 hs hd' j).congr_of_eventuallyEq hh
  rw [hi.first.fderiv, hj.first.fderiv]
  exact glSpectral_frame_edge_covariance_contraction M U (glMatrix_sortedGram M).1 i j
    g h _ _ _ _ hi hj

end GLNSpde
