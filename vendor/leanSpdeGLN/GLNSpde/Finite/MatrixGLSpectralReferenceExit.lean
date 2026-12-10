module

public import GLNSpde.Finite.MatrixGLSpectralLocalCoupling
public import GLNSpde.Finite.MatrixGLSpectralChartExitComparison

/-! Recover the original unscaled decreasing spectrum from the coupled
normalized increasing log reference, and transfer uniform reference bounds
to the actual matrix compact exit. -/

@[expose] public section
open Set InterlacingDiffusions
open scoped BigOperators NNReal
namespace GLNSpde
open Draft

/-- Inverse of exactly the paper's quarter-time and exponential edge scaling. -/
noncomputable def matrixUnscaledReferenceRow {n : ℕ} (Y : Path (StrictY n))
    (t : Time) (i : Fin n) : ℝ := Real.exp ((Y (4*t)).val i.rev+2*(n:ℝ)*(t:ℝ))

theorem matrixUnscaledReferenceRow_pos {n : ℕ} (Y : Path (StrictY n)) (t : Time) (i : Fin n) :
    0 < matrixUnscaledReferenceRow Y t i := Real.exp_pos _

theorem matrixUnscaledReferenceRow_strictAnti {n : ℕ} (Y : Path (StrictY n)) (t : Time) :
    StrictAnti (matrixUnscaledReferenceRow Y t) := by
  intro i j hij
  apply Real.exp_lt_exp.mpr
  have hh := (Y (4*t)).property (Fin.rev_lt_rev.mpr hij)
  linarith

theorem matrixUnscaledReferenceRow_continuous {n : ℕ} (Y : Path (StrictY n)) :
    Continuous (matrixUnscaledReferenceRow Y) := by
  apply continuous_pi
  intro i
  unfold matrixUnscaledReferenceRow
  have hv : Continuous (fun t : Time => (Y (4*t)).val i.rev) :=
    (continuous_apply i.rev).comp (continuous_subtype_val.comp
      (Y.continuous.comp (continuous_const.mul continuous_id)))
  exact Real.continuous_exp.comp (hv.add (by fun_prop))

/-- Equality of normalized log rows gives equality of the original actual
spectrum through the same literal compact exit, with every scale explicit. -/
theorem spectralChart_sortedGram_eq_unscaledReference_onPrefix {n : ℕ} {Ω : Type}
    (M : Process Ω (ComplexMatrix n)) (m : ℕ) (T : Time) (ω : Ω)
    (hMc : Continuous (fun t => M t ω))
    (hzero : glGramCoordinates M 0 ω ∈ spectralChartCompactStratum n m)
    (Y : Path (StrictY n))
    (hcmp : ∀ S : Time, S/4 ≤ spectralChartStratumExit M m T ω →
      spectralChartEdgeLogProcess M S ω = (Y S).val)
    (t : Time) (ht : t ≤ spectralChartStratumExit M m T ω) :
    (glMatrix_sortedGram (M t ω)).1 = matrixUnscaledReferenceRow Y t := by
  have hscale : (4*t)/4 = t := by ring
  have hh := hcmp (4*t) (by rw [hscale]; exact ht)
  have hp := (spectralChartStratumExit_prefix_simple_positive M m T ω hMc hzero t ht).2
  funext i
  have hi := congrFun hh i.rev
  simp only [spectralChartEdgeLogProcess,spectralChartLogEdgePath,hscale,Fin.rev_rev] at hi
  unfold matrixUnscaledReferenceRow
  rw [← hi]
  have he : (Real.log ((glMatrix_sortedGram (M t ω)).1 i)-(n:ℝ)*((4*t:Time):ℝ)/2)+
      2*(n:ℝ)*(t:ℝ) = Real.log ((glMatrix_sortedGram (M t ω)).1 i) := by
    push_cast
    ring
  rw [he,Real.exp_log (hp i)]

/-- Strict uniform bounds of the same-driver global reference prevent an
actual compact exit. Such bounds will be exhausted in canonical path law;
they remain explicit in this finite deterministic comparison lemma. -/
theorem spectralChartStratumExit_eq_horizon_of_logReference_bounds
    {n : ℕ} {Ω : Type} (M : Process Ω (ComplexMatrix n)) (m : ℕ) (T : Time) (ω : Ω)
    (hMc : Continuous (fun t => M t ω))
    (hzero : glGramCoordinates M 0 ω ∈ spectralChartCompactStratum n m)
    (Y : Path (StrictY n))
    (hcmp : ∀ S : Time, S/4 ≤ spectralChartStratumExit M m T ω →
      spectralChartEdgeLogProcess M S ω = (Y S).val)
    (hsum : ∀ t ≤ T, (∑ i, matrixUnscaledReferenceRow Y t i) < (m:ℝ)+1)
    (hpos : ∀ t ≤ T, ∀ i, spectralChartFloor m < matrixUnscaledReferenceRow Y t i)
    (hgap : ∀ t ≤ T, ∀ i j, i ≠ j → spectralChartFloor m <
      |matrixUnscaledReferenceRow Y t i-matrixUnscaledReferenceRow Y t j|) :
    spectralChartStratumExit M m T ω = T :=
  spectralChartStratumExit_eq_horizon_of_stopped_spectral_comparison M m T ω hMc
    (matrixUnscaledReferenceRow Y)
    (spectralChart_sortedGram_eq_unscaledReference_onPrefix M m T ω hMc hzero Y hcmp)
    hsum hpos hgap

end GLNSpde
