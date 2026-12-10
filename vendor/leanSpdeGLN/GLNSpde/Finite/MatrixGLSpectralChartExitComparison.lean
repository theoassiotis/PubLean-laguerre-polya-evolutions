module

public import GLNSpde.Finite.MatrixGLSpectralChartGramBound

/-! Deterministic nonexit seam for the stopped-spectrum comparison. The
comparison and uniform reference bounds remain explicit hypotheses. -/

@[expose] public section
open Set
open scoped BigOperators NNReal
open LaguerreGeneral.Internal
open MatrixBougerol.MultiplicativeCoordinates
namespace GLNSpde
open Draft

theorem spectralChartGram_sensor_pos_of_spectral_bounds {n m : ℕ} (M : ComplexMatrix n)
    (hsum : (∑ i, (glMatrix_sortedGram M).1 i) < (m:ℝ)+1)
    (hpos : ∀ i, spectralChartFloor m < (glMatrix_sortedGram M).1 i)
    (hgap : ∀ i j, i ≠ j → spectralChartFloor m <
      |(glMatrix_sortedGram M).1 i-(glMatrix_sortedGram M).1 j|) :
    0 < spectralChartStratumSensor n m (coordinatesOfMatrix (glLeftGram M)) := by
  apply (spectralChartStratumSensor_pos_iff _).mpr
  refine ⟨(spectralChartGramCoordinate_norm_le_spectralSum M).trans_lt hsum,?_,?_⟩
  · intro i
    simpa only [spectralChartEigenvalue_coordinates _ (glLeftGram_isHermitian _),
      glMatrix_sortedGram,glMatrix_hermitianGram] using hpos i
  · intro i j hij
    simpa only [spectralChartEigenvalue_coordinates _ (glLeftGram_isHermitian _),
      glMatrix_sortedGram,glMatrix_hermitianGram] using hgap i j hij

/-- A stopped actual spectrum agreeing with a uniformly interior reference
row cannot leave that compact stratum before its deterministic cap. -/
theorem spectralChartStratumExit_eq_horizon_of_stopped_spectral_comparison
    {n : ℕ} {Ω : Type} (M : Process Ω (ComplexMatrix n)) (m : ℕ) (T : Time) (ω : Ω)
    (hM : Continuous (fun t => M t ω)) (q : Time → Fin n → ℝ)
    (hcmp : ∀ t ≤ spectralChartStratumExit M m T ω, (glMatrix_sortedGram (M t ω)).1 = q t)
    (hsum : ∀ t ≤ T, (∑ i, q t i) < (m:ℝ)+1)
    (hpos : ∀ t ≤ T, ∀ i, spectralChartFloor m < q t i)
    (hgap : ∀ t ≤ T, ∀ i j, i ≠ j → spectralChartFloor m < |q t i-q t j|) :
    spectralChartStratumExit M m T ω = T := by
  apply le_antisymm (boundedClosedExitTime_le _ T ω)
  by_contra hn
  have ht : spectralChartStratumExit M m T ω < T := lt_of_not_ge hn
  have htouch := boundedClosedExitTime_touch
    (fun t ω => spectralChartStratumSensor n m (glGramCoordinates M t ω)) T ω
    ((continuous_spectralChartStratumSensor n m).comp
      (spectralChart_continuous_gramCoordinates.comp hM)) ht
  have hle := boundedClosedExitTime_le
    (fun t ω => spectralChartStratumSensor n m (glGramCoordinates M t ω)) T ω
  have hrow := hcmp _ le_rfl
  have hp := spectralChartGram_sensor_pos_of_spectral_bounds (M (spectralChartStratumExit M m T ω) ω)
    (by rw [hrow]; exact hsum _ hle)
    (by rw [hrow]; exact hpos _ hle)
    (by rw [hrow]; exact hgap _ hle)
  exact (not_le_of_gt hp) htouch

end GLNSpde
