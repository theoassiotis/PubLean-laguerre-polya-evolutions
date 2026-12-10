import GLNSpde.Entire.GLPositiveCatalogueWindow
import GLNSpde.Entire.GLContourWindowVersions
import GLNSpde.Entire.ContourWindowGluing

/-! Glue the stopped residues of the moving GL contours. The resulting
local tests hold for the canonical entire law of Proposition 2.18. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology
open MatrixBougerol.RelativeNullAugmentation

namespace GLNSpde
open Draft

local notation "glμ[" θ "," v "]" => positiveCanonicalPathLaw (glBoundaryPathFamily θ v)

private theorem glPositive_zero_localTests_of_contourWindows
    (θ : ℝ) (v : UpsilonPlus) (hv : strictPositive v.val.1)
    (i j : ℕ) (Y₁ Y₂ B : Path LPPlus → Path ℝ)
    (hY₁ : StronglyAdapted (relativeFiltration glμ[θ,v].toMeasure pathFiltration) (fun t p => Y₁ p t))
    (hY₂ : StronglyAdapted (relativeFiltration glμ[θ,v].toMeasure pathFiltration) (fun t p => Y₂ p t))
    (hB : StronglyAdapted (relativeFiltration glμ[θ,v].toMeasure pathFiltration) (fun t p => B p t))
    (hVersions : ∀ᵐ p ∂glμ[θ,v].toMeasure, ∀ t,
      Y₁ p t = glPositiveZeroResidual θ i t p ∧ Y₂ p t = glPositiveZeroResidual θ j t p ∧
      B p t = glPositiveZeroBracket i j t p) :
    let F := relativeFiltration glμ[θ,v].toMeasure pathFiltration
    isLocalMartingale glμ[θ,v].toMeasure F (fun t p => Y₁ p t) ∧
      isLocalMartingale glμ[θ,v].toMeasure F (fun t p => Y₁ p t * Y₂ p t - B p t) := by
  intro F
  let L := glPositiveContourSpectralRadius i j
  let margins := glPositiveContourCatalogue i j
  obtain ⟨C, hC⟩ := exists_glCompactJetStop_exhaustion (fun n => (L n : ℝ)) glμ[θ,v].toMeasure
  let τ (n : ℕ) := glCompactJetStop (L n) (C n : ℝ≥0) (n : Time)
  let A (n : ℕ) := glCompactJetStartEvent (L n) (C n : ℝ≥0)
  have hF : ∀ t, (pathFiltration (S := LPPlus)) t ≤ F t :=
    le_relativeFiltration glμ[θ,v].toMeasure pathFiltration
  have hτ (n : ℕ) : IsStoppingTime F (fun p => (τ n p : WithTop Time)) :=
    fun t => hF t _ (isStoppingTime_glCompactJetStop (L n) (C n : ℝ≥0) (n : Time) t)
  have hτEx : ∀ᵐ p ∂glμ[θ,v].toMeasure, Tendsto (fun n => τ n p) atTop atTop := by
    filter_upwards [hC] with p hp
    exact tendsto_natCast_atTop_atTop.congr' (hp.mono fun _ h => h.2.symm)
  have hCatEx : ∀ᵐ p ∂glμ[θ,v].toMeasure, Tendsto (fun K => huaPickrellCatalogueExit margins K
      (huaPickrellContourTolerance K) (K : Time) p) atTop atTop :=
    (ae_tendsto_glPositiveContourCatalogueExit θ v hv).mono (fun _ hp => hp i j)
  have hInit : ∀ᵐ p ∂glμ[θ,v].toMeasure, Y₁ p 0 = 0 ∧ Y₂ p 0 = 0 ∧ B p 0 = 0 := by
    filter_upwards [hVersions] with p hp
    simpa only [glPositiveZeroResidual_zero, glPositiveZeroBracket_zero] using hp 0
  apply isLocalMartingale_pair_of_contourWindows F hF margins τ A hτ hτEx
    (fun _ _ h => mem_glCompactJetStartEvent_of_stop_pos h) hCatEx Y₁ Y₂ B hY₁ hY₂ hB hInit
  intro K n k hk
  obtain ⟨U, V, W, hU, hV, hW, hExact⟩ :=
    glPositiveCatalogueWindow_zeroStoppedTests θ v hv i j K n k hk (K : Time) (C K : ℝ≥0)
  exact exists_glFixedContourRootTests_continuousVersions θ i j _ _ _
    (ae_glPositiveCanonicalPath_strict θ v hv) (continuous_hpCatalogueWindowStop margins K n (K : Time) (τ K))
    Y₁ Y₂ B hVersions U V W hU hV hW hExact

/-- The strict-start GL law has one family of continuous zero residuals
and brackets in the relative natural filtration. Their local martingale
tests are obtained from the stochastic residues on the adapted windows. -/
theorem exists_glPositiveZeroLocalTests_of_contours
    (θ : ℝ) (v : UpsilonPlus) (hv : strictPositive v.val.1) :
    let F := relativeFiltration glμ[θ,v].toMeasure pathFiltration
    ∃ (J : ℕ → Path LPPlus → Path ℝ) (A : ℕ → ℕ → Path LPPlus → Path ℝ),
      (∀ i, isLocalMartingale glμ[θ,v].toMeasure F (fun t p => J i p t)) ∧
      (∀ i j, isLocalMartingale glμ[θ,v].toMeasure F (fun t p => J i p t * J j p t - A i j p t)) ∧
      ∀ᵐ p ∂glμ[θ,v].toMeasure, ∀ t,
        (∀ i, J i p t = glPositiveZeroResidual θ i t p) ∧
        ∀ i j, A i j p t = glPositiveZeroBracket i j t p := by
  obtain ⟨_, J, A, _, hJ, hA, hEq⟩ :=
    exists_glPositiveZeroProcessVersions θ glμ[θ,v] (ae_glPositiveCanonicalPath_strict θ v hv)
  have hTest (i j : ℕ) := glPositive_zero_localTests_of_contourWindows θ v hv i j
    (J i) (J j) (A i j) (hJ i) (hJ j) (hA i j)
    (hEq.mono fun _ hp t => ⟨((hp t).1 i).2, ((hp t).1 j).2, (hp t).2 i j⟩)
  exact ⟨J, A, fun i => (hTest i i).1, fun i j => (hTest i j).2,
    hEq.mono fun _ hp t => ⟨fun i => ((hp t).1 i).2, (hp t).2⟩⟩

end GLNSpde
