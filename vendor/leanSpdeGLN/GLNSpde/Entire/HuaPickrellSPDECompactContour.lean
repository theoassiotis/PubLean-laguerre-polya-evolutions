import GLNSpde.Entire.HuaPickrellSPDEFixedContour
import GLNSpde.Entire.HuaPickrellSPDEJetCompactClock

/-! One compact spectral cap supplies the actual logarithmic tests on
both circles and the real stopped zero martingales. -/

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped NNReal

namespace GLNSpde
open Draft

/-- The actual Cauchy fixed-circle stochastic residue theorem with its
common raw compact clock. The supplied labels must remain isolated on
the capped initial window. -/
theorem hpSPDE_compactFixedContour_zeroStoppedTests
    {s : ℂ} {μ : PathLaw (LP (1/2))} {M : HPJetPath → Path Entire}
    (hSPDE : isSPDEMartingale Subtype.val μ (hpDrift s) 2 M)
    (roots : HPJetPath → Time → ZeroIndex → ℝ) (i j : ZeroIndex)
    {c₁ c₂ : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (ρ : ℝ) (hρ : 0 < ρ) (L : ℝ) (N : ℝ≥0) (T : Time)
    (hL : ∀ z ∈ sphere c₁ r₁ ∪ sphere c₂ r₂, ‖z‖ + ρ ≤ L)
    (δ : ℝ) (hδ : 0 < δ)
    (hIsolate :
      let K := sphere c₁ r₁ ∪ sphere c₂ r₂
      let safe := fun f => hpCompactSpectralFloor K f - δ
      let τ := hpCompactJetStop s L N safe T
      let E := hpCompactJetStartEvent s L N safe
      ∀ᵐ p ∂μ.toMeasure, p ∈ E → ∀ u ≤ τ p,
        labelsSignedZeros (p u).val (roots p u) ∧
          hpFixedContourIsolates (roots p u) i c₁ r₁ ∧
          hpFixedContourIsolates (roots p u) j c₂ r₂) :
    let K := sphere c₁ r₁ ∪ sphere c₂ r₂
    let safe := fun f => hpCompactSpectralFloor K f - δ
    let E := hpCompactJetStartEvent s L N safe
    let τ := hpCompactJetStop s L N safe T
    let a : HPJetPath → Time := fun _ => 0
    let b (t : Time) (p : HPJetPath) := min t (τ p)
    ∃ U V W : Time → HPJetPath → ℝ,
      Martingale U pathFiltration μ.toMeasure ∧ Martingale V pathFiltration μ.toMeasure ∧
      Martingale W pathFiltration μ.toMeasure ∧ ∀ᵐ p ∂μ.toMeasure, ∀ t,
        U t p = hpFixedContourRootResidual s id roots i a b E t p ∧
        V t p = hpFixedContourRootResidual s id roots j a b E t p ∧
        W t p = U t p * V t p - hpFixedContourRootCompensator roots i j a b E t p := by
  intro K safe E τ a b
  have hK : IsCompact K := (isCompact_sphere c₁ r₁).union (isCompact_sphere c₂ r₂)
  have hSafe : Continuous safe := (continuous_hpCompactSpectralFloor hK).sub continuous_const
  have hτ : IsStoppingTime pathFiltration (fun p => (τ p : WithTop Time)) :=
    isStoppingTime_hpCompactJetStop s L N hSafe T
  have hE : MeasurableSet[pathFiltration 0] E :=
    measurableSet_hpCompactJetStartEvent s L N hSafe
  have hL' (z : ℂ) (hz : z ∈ K) : ‖z‖ ≤ L :=
    (le_add_of_nonneg_right hρ.le).trans (hL z hz)
  refine hpSPDE_fixedContour_zeroStoppedTests hSPDE roots i j hr₁ hr₂ ρ hρ τ hτ N δ hδ E hE
    (fun z hz w hw => hpCompactJetStop_bounds s L N hSafe T hρ.le (hL z hz) (hL w hw))
    ?_ ?_ ?_
  · exact ae_of_all _ fun p he u hu z hz =>
      hpCompactJetStop_contourBound hK δ hz (hL' z hz) he hu
  · exact ae_of_all _ fun p _ u hu0 hu z hz w hw =>
      hpCompactJetStop_covariationJets hSafe (hL' z (Or.inl hz)) (hL' w (Or.inr hw)) hu0 hu
  · filter_upwards [hIsolate] with p hp t he u hu
    exact hp he u (hu.trans (min_le_right _ _))

end GLNSpde
