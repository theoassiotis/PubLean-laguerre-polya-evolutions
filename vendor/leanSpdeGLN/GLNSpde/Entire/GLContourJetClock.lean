import GLNSpde.Entire.GLPositiveContourCovariation
import GLNSpde.Entire.HuaPickrellSPDEJetExhaustion

/-! Compact spectral jets of a positive entire path share one raw
stopping time. We use the pure positive embedding into the signed
Laguerre–Pólya carrier and retain the exact entire function. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace GLNSpde
open Draft

/-- A positive entire function with its original value and the signed
canonical membership witness. -/
def glContourAsSigned (f : LPPlus) : LP (1/2) :=
  ⟨f.val, by
    have h := signedCanonical_glPurePositiveSignedState (positiveCanonicalHomeomorph.symm f)
    rw [Homeomorph.apply_symm_apply] at h
    rw [← h]
    exact (signedCanonicalHomeomorph (glPurePositiveSignedState (positiveCanonicalHomeomorph.symm f))).property⟩

@[simp] theorem glContourAsSigned_val (f : LPPlus) : (glContourAsSigned f).val = f.val := rfl

theorem continuous_glContourAsSigned : Continuous glContourAsSigned :=
  continuous_subtype_val.subtype_mk _

/-- View the positive entire path in the signed space, preserving its
underlying entire path pointwise. -/
def glContourAsSignedPath (p : Path LPPlus) : HPJetPath :=
  ⟨fun t => glContourAsSigned (p t), continuous_glContourAsSigned.comp p.continuous⟩

@[simp] theorem glContourAsSignedPath_val (p : Path LPPlus) (t : Time) :
    (glContourAsSignedPath p t).val = (p t).val := rfl

theorem measurable_glContourAsSignedPath_past (t : Time) :
    Measurable[pathFiltration (S := LPPlus) t, pathFiltration (S := LP (1/2)) t]
      glContourAsSignedPath :=
  measurable_iff_comap_le.mpr (pathFiltration_comap_le pathFiltration glContourAsSignedPath
    (fun q => continuous_glContourAsSigned.measurable.comp (pathFiltration_measurable_eval q q le_rfl)) t)

private theorem measurable_glContourAsSignedPath : Measurable glContourAsSignedPath := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact continuous_glContourAsSigned.measurable.comp (ContinuousMap.measurable_eval t)

/-- A compact spectral ball supplies one amplitude clock for both GL
collars and the pair of spectral parameters. -/
def glCompactJetStop (L : ℝ) (N : ℝ≥0) (T : Time) (p : Path LPPlus) : Time :=
  hpCompactJetStop 0 L N (fun _ => 1) T (glContourAsSignedPath p)

/-- The start event includes time zero in the closed jet bounds. -/
def glCompactJetStartEvent (L : ℝ) (N : ℝ≥0) : Set (Path LPPlus) :=
  glContourAsSignedPath ⁻¹' hpCompactJetStartEvent 0 L N (fun _ => 1)

theorem isStoppingTime_glCompactJetStop (L : ℝ) (N : ℝ≥0) (T : Time) :
    IsStoppingTime pathFiltration (fun p => (glCompactJetStop L N T p : WithTop Time)) :=
  fun t => (isStoppingTime_hpCompactJetStop 0 L N continuous_const T t).preimage
    (measurable_glContourAsSignedPath_past t)

theorem glCompactJetStop_le (L : ℝ) (N : ℝ≥0) (T : Time) (p : Path LPPlus) :
    glCompactJetStop L N T p ≤ T :=
  hpCompactJetStop_le 0 L N (fun _ => 1) T _

theorem measurableSet_glCompactJetStartEvent (L : ℝ) (N : ℝ≥0) :
    MeasurableSet[pathFiltration 0] (glCompactJetStartEvent L N) :=
  (measurableSet_hpCompactJetStartEvent 0 L N continuous_const).preimage
    (measurable_glContourAsSignedPath_past 0)

theorem mem_glCompactJetStartEvent_of_stop_pos {L : ℝ} {N : ℝ≥0} {T : Time} {p : Path LPPlus}
    (h : 0 < glCompactJetStop L N T p) : p ∈ glCompactJetStartEvent L N :=
  mem_hpCompactJetStartEvent_of_stop_pos h

/-- Value and first two derivatives on the entire ball, through the
upper stopping time and including the initial value. -/
theorem glCompactJetStop_stateJets {L : ℝ} {N : ℝ≥0} {T : Time} {z : ℂ}
    (hzL : ‖z‖ ≤ L) {p : Path LPPlus} (hp : p ∈ glCompactJetStartEvent L N)
    {u : Time} (hu : u ≤ glCompactJetStop L N T p) :
    ‖(p u).val.val z‖ ≤ (N : ℝ) ∧
      ‖deriv (p u).val.val z‖ ≤ (N : ℝ) ∧ ‖deriv (deriv (p u).val.val) z‖ ≤ (N : ℝ) := by
  simpa only [glContourAsSignedPath_val] using hpCompactJetStop_stateJets continuous_const hzL hp hu

/-- Unscaled covariance and all derivative jets, through the upper
stopping time at positive integration times. -/
theorem glCompactJetStop_covariationJets {L : ℝ} {N : ℝ≥0} {T : Time} {z w : ℂ}
    (hzL : ‖z‖ ≤ L) (hwL : ‖w‖ ≤ L) {p : Path LPPlus} {u : Time} (hu0 : 0 < u)
    (hu : u ≤ glCompactJetStop L N T p) :
    ‖covariationDensity (p u).val.val z w‖ ≤ (N : ℝ) ∧
      ‖deriv (fun a => covariationDensity (p u).val.val a w) z‖ ≤ (N : ℝ) ∧
      ‖deriv (covariationDensity (p u).val.val z) w‖ ≤ (N : ℝ) ∧
      ‖deriv (fun a => deriv (covariationDensity (p u).val.val a) w) z‖ ≤ (N : ℝ) := by
  simpa only [glContourAsSignedPath_val] using hpCompactJetStop_covariationJets continuous_const hzL hwL hu0 hu

/-- Deterministic amplitude caps can grow with arbitrary spectral radii.
Their GL stopped horizons exhaust time almost surely. -/
theorem exists_glCompactJetStop_exhaustion (L : ℕ → ℝ) (P : Measure (Path LPPlus)) [IsFiniteMeasure P] :
    ∃ C : ℕ → ℕ, ∀ᵐ p ∂P, ∀ᶠ n in atTop,
      p ∈ glCompactJetStartEvent (L n) (C n : ℝ≥0) ∧
        glCompactJetStop (L n) (C n : ℝ≥0) (n : Time) p = n := by
  obtain ⟨C,hC⟩ := exists_hpCompactJetStop_exhaustion 0 L (Measure.map glContourAsSignedPath P)
  exact ⟨C, ae_of_ae_map measurable_glContourAsSignedPath.aemeasurable hC⟩

end GLNSpde
