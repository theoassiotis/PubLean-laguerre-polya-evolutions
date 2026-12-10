module

public import GLNSpde.Finite.MatrixGLSpectralChartLogEdgeIntegral

/-! Exact chamber/order and exponential bridges for the source normalized
log spectrum. Strictness is explicitly retained as a simple-spectrum premise. -/

@[expose] public section

open Set
open scoped NNReal
namespace GLNSpde
open Draft

/-- A positive simple decreasing row has strictly increasing reversed logs. -/
theorem spectralChart_strictMono_reversed_log {n : ℕ} (x : Fin n → ℝ)
    (hx : Antitone x) (hi : Function.Injective x) (hp : ∀ i, 0 < x i) (c : ℝ) :
    StrictMono (fun i : Fin n => Real.log (x i.rev)-c) := by
  have hs : StrictAnti x := hx.strictAnti_iff_injective.mpr hi
  intro i j hij
  have hr : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
  have hxx : x i.rev < x j.rev := hs hr
  exact sub_lt_sub_right ((Real.log_lt_log_iff (hp _) (hp _)).mpr hxx) c

/-- Exact strict-order adapter for the actual edge log spectrum. -/
theorem spectralChartLogEdgePath_sortedGram_strictMono {n : ℕ}
    (p : Path (ComplexMatrix n)) (T : Time)
    (hs : Function.Injective (glMatrix_sortedGram (p (T/4))).1)
    (hp : ∀ i, 0 < (glMatrix_sortedGram (p (T/4))).1 i) :
    StrictMono (spectralChartLogEdgePath
      (fun t i => Real.log ((glMatrix_sortedGram (p t)).1 i)) T) := by
  exact spectralChart_strictMono_reversed_log _ (glMatrix_sortedGram (p (T/4))).2.1 hs hp _

/-- Exponentiation of the reversed log edge coordinate gives exactly the
source's decreasing squared-singular-value observation at reversed index. -/
theorem spectralChartLogEdgePath_exp_sortedGram {n : ℕ}
    (p : Path (ComplexMatrix n)) (T : Time) (i : Fin n)
    (hp : 0 < (glMatrix_sortedGram (p (T/4))).1 i.rev) :
    Real.exp (spectralChartLogEdgePath
      (fun t j => Real.log ((glMatrix_sortedGram (p t)).1 j)) T i) =
      (glMatrix_edgeSpectrumPath p T).1 i.rev := by
  rw [spectralChartLogEdgePath,Real.exp_sub,Real.exp_log hp,
    glMatrix_edgeSpectrumPath_apply]
  have he : -(n:ℝ)*(T:ℝ)/2 = -((n:ℝ)*(T:ℝ)/2) := by ring
  rw [he,Real.exp_neg]
  ring

/-- Taking log of the normalized source spectrum recovers precisely the
reversed log path, with positivity made explicit. -/
theorem spectralChartLogEdgePath_log_sortedGram {n : ℕ}
    (p : Path (ComplexMatrix n)) (T : Time) (i : Fin n)
    (hp : 0 < (glMatrix_sortedGram (p (T/4))).1 i.rev) :
    spectralChartLogEdgePath (fun t j => Real.log ((glMatrix_sortedGram (p t)).1 j)) T i =
      Real.log ((glMatrix_edgeSpectrumPath p T).1 i.rev) := by
  rw [← spectralChartLogEdgePath_exp_sortedGram p T i hp,Real.log_exp]

end GLNSpde
