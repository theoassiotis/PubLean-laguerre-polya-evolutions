module

public import GLNSpde.Finite.MatrixGLSpectralChartNoise
public import GLNSpde.Finite.MatrixGLSpectralChartStoppedIto

/-! A globally continuous representative of the actual normalized spectral
noise on a fixed positive simple chart. Only the reciprocal is clipped;
on the chart it agrees exactly with the proved actual gradient row. -/

@[expose] public section

open Filter Set Matrix
open scoped BigOperators Topology
open MatrixBougerol.MultiplicativeCoordinates

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde

open Draft

/-- Globally continuous cutoff-gradient coefficient. The strictly positive
floor prevents a singular denominator outside the intended chart. -/
noncomputable def spectralChartCutoffNoiseCoefficient {n : ℕ}
    (g : Fin n → (MatrixDriver n → ℝ) → ℝ) (ε : Fin n → ℝ)
    (M : ComplexMatrix n) (i : Fin n) (a : MatrixDriver n) : ℝ :=
  fderiv ℝ (g i) (coordinatesOfMatrix (glLeftGram M))
    (coordinatesOfMatrix (glLeftGramDiffusion a M)) /
      (2 * max (ε i) (g i (coordinatesOfMatrix (glLeftGram M))))

/-- The clipped representative is globally continuous on matrix states. -/
theorem continuous_spectralChartCutoffNoiseCoefficient {n : ℕ}
    (g : Fin n → (MatrixDriver n → ℝ) → ℝ) (hg : ∀ i, ContDiff ℝ 2 (g i))
    (ε : Fin n → ℝ) (hε : ∀ i, 0 < ε i) (i : Fin n) (a : MatrixDriver n) :
    Continuous (fun M => spectralChartCutoffNoiseCoefficient g ε M i a) := by
  have hgram : Continuous (glLeftGram (n := n)) := by unfold glLeftGram; fun_prop
  have hc : Continuous (coordinatesOfMatrix (n := Fin n)) := by
    apply continuous_pi
    intro c
    exact MatrixBougerol.JointSourceMatrices.continuous_entry c.2.2 c.1 c.2.1
  have hX := hc.comp hgram
  have hD := ((hg i).continuous_fderiv (by norm_num)).comp hX
  apply hD.clm_apply ((hc.comp (continuous_glLeftGramDiffusion a))) |>.div
    (continuous_const.mul (continuous_const.max ((hg i).continuous.comp hX)))
  intro M
  exact mul_ne_zero (by norm_num) (ne_of_gt ((hε i).trans_le (le_max_left _ _)))

/-- On the intended chart the clipped representative is literally the
actual normalized spectral coefficient, with no approximation error. -/
theorem spectralChartCutoffNoiseCoefficient_eq {n : ℕ}
    (g : Fin n → (MatrixDriver n → ℝ) → ℝ) (ε : Fin n → ℝ)
    (M : ComplexMatrix n) (i : Fin n) (a : MatrixDriver n)
    (hg : g i =ᶠ[𝓝 (coordinatesOfMatrix (glLeftGram M))] spectralChartEigenvalue i)
    (hε : ε i ≤ (glMatrix_sortedGram M).1 i) :
    spectralChartCutoffNoiseCoefficient g ε M i a = spectralChartNoiseCoefficient M i a := by
  unfold spectralChartCutoffNoiseCoefficient spectralChartNoiseCoefficient
  rw [hg.fderiv_eq, spectralChart_cutoff_value M i (g i) hg, max_eq_right hε]

/-- Chart hypotheses force the globally continuous representative to have
the exact orthonormal rows needed by Brownian rotation. -/
theorem spectralChartCutoffNoiseCoefficient_rowGram {n : ℕ}
    (g : Fin n → (MatrixDriver n → ℝ) → ℝ) (ε : Fin n → ℝ)
    (hε : ∀ i, 0 < ε i) (M : ComplexMatrix n)
    (hs : Function.Injective (glMatrix_sortedGram M).1)
    (hg : ∀ i, g i =ᶠ[𝓝 (coordinatesOfMatrix (glLeftGram M))] spectralChartEigenvalue i)
    (hbound : ∀ i, ε i ≤ (glMatrix_sortedGram M).1 i) (i j : Fin n) :
    (∑ a, spectralChartCutoffNoiseCoefficient g ε M i a * spectralChartCutoffNoiseCoefficient g ε M j a) =
      if i=j then 1 else 0 := by
  simp_rw [spectralChartCutoffNoiseCoefficient_eq g ε M i _ (hg i) (hbound i),
    spectralChartCutoffNoiseCoefficient_eq g ε M j _ (hg j) (hbound j)]
  exact spectralChartNoiseCoefficient_rowGram M hs (fun k => (hε k).trans_le (hbound k)) i j

end GLNSpde
