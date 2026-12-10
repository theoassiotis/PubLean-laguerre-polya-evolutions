import GLNSpde.Entire.ContourWindowClocks
import GLNSpde.Entire.GLFixedContourCompactWindow
import GLNSpde.Entire.GLPositiveContourCatalogue

/-! Selected moving contours for the GL canonical law in Proposition 2.18.
Each active interval uses the compact stochastic residue theorem for its
one or two fixed circles. -/

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped NNReal

namespace GLNSpde
open Draft

local notation "glμ[" θ "," v "]" =>
  (positiveCanonicalPathLaw (glBoundaryPathFamily θ v) : Measure (Path LPPlus))

/-- The actual GL SPDE gives the two selected zero increments and their
compensated product on the common stopped contour window. -/
theorem glPositiveCatalogueWindow_zeroStoppedTests
    (θ : ℝ) (v : UpsilonPlus) (hv : strictPositive v.val.1)
    (i j K n k : ℕ) (hk : k ≤ K) (T : Time) (N : ℝ≥0) :
    let L := glPositiveContourSpectralRadius i j K
    let margins := glPositiveContourCatalogue i j
    let τ := glCompactJetStop L N T
    let E := hpCatalogueWindowEvent margins K n k T τ (glCompactJetStartEvent L N)
    let a := hpCatalogueWindowStart margins K n T τ
    let b := hpCatalogueWindowStop margins K n T τ
    ∃ U V W : Time → Path LPPlus → ℝ,
      Martingale U pathFiltration glμ[θ,v] ∧ Martingale V pathFiltration glμ[θ,v] ∧
      Martingale W pathFiltration glμ[θ,v] ∧ ∀ᵐ p ∂glμ[θ,v], ∀ t,
        U t p = glFixedContourRootResidual θ id i a b E t p ∧
        V t p = glFixedContourRootResidual θ id j a b E t p ∧
        W t p = U t p * V t p - glFixedContourRootCompensator id i j a b E t p := by
  intro L margins τ E a b
  let ε := huaPickrellContourTolerance K
  let σ (m : ℕ) := huaPickrellLocalContourSwitchTimes margins K ε T m
  let β := hpCatalogueWindowStart margins K (n+1) T τ
  let CD := glPositiveContours i j k
  have hτ := isStoppingTime_glCompactJetStop L N T
  have ha := isStoppingTime_hpCatalogueWindowStart margins K n T τ hτ
  have hβ := isStoppingTime_hpCatalogueWindowStart margins K (n+1) T τ hτ
  have haβ (p : Path LPPlus) : a p ≤ β p :=
    min_le_min_right _ (monotone_huaPickrellLocalContourSwitchTimes margins K ε T p
      (Nat.le_succ n))
  have hE : MeasurableSet[ha.measurableSpace] E :=
    measurableSet_hpCatalogueWindowEvent margins K n k T τ hτ _
      (measurableSet_glCompactJetStartEvent L N)
  have hL := glPositiveContourSpectralRadius_bounds i j hk
  have hGeometry (p : Path LPPlus) (he : p ∈ E) (u : Time) (hu : u ∈ Icc (a p) (β p))
      (hp : strictPositive (positiveCanonicalHomeomorph.symm (p u)).val.1) :
      glPositiveDiskIsolatesZero p i u (glPositiveContourCenter CD.1) (glPositiveContourRadius CD.1) ∧
      glPositiveDiskIsolatesZero p j u (glPositiveContourCenter CD.2) (glPositiveContourRadius CD.2) ∧
      ∀ z ∈ sphere (glPositiveContourCenter CD.1) |glPositiveContourRadius CD.1| ∪
        sphere (glPositiveContourCenter CD.2) |glPositiveContourRadius CD.2|,
        ε ≤ ‖(p u).val.val z‖ := by
    have hStartEq : a p = σ n p := min_eq_left he.2
    have hAct : σ n p < σ (n+1) p := he.1.1.2
    have hu' : u ∈ Icc (σ n p) (σ (n+1) p) :=
      ⟨hStartEq ▸ hu.1, hu.2.trans (min_le_left _ _)⟩
    have hSel : huaPickrellContourSwitchIndex (glPositiveContourCatalogue i j) K ε T n p = k :=
      he.1.1.1.1
    have h := glPositiveSelectedContourWindow (p := p) i j K n T hp hAct hu'
    rw [hSel] at h
    refine ⟨h.1, h.2.1, fun z hz => ?_⟩
    rcases hz with hz | hz
    · rw [abs_of_pos (glPositiveContourRadius_pos CD.1)] at hz
      exact h.2.2.1 z hz
    · rw [abs_of_pos (glPositiveContourRadius_pos CD.2)] at hz
      exact h.2.2.2.1 z hz
  refine glFixedContour_zeroStoppedTests_of_compactWindow θ v i j a β ha hβ haβ L N
    (fun p => min_le_right _ _) E hE (glPositiveContourRadius_pos CD.1).le
    (glPositiveContourRadius_pos CD.2).le hL.1 hL.2 ε (huaPickrellContourTolerance_pos K)
    (ae_of_all _ fun _ he => he.1.2) ?_ ?_
  · filter_upwards [ae_glPositiveCanonicalPath_strict θ v hv] with p hp he u hu
    exact (hGeometry p he u hu (hp u)).2.2
  · filter_upwards [ae_glPositiveCanonicalPath_strict θ v hv] with p hp he u hu
    obtain ⟨hi, hj, _⟩ := hGeometry p he u hu (hp u)
    exact ⟨hp u, hi, hj⟩

end GLNSpde
