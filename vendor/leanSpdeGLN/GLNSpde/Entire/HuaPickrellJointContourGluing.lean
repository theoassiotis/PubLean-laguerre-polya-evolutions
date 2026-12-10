import GLNSpde.Entire.HuaPickrellJointContourCatalogue
import GLNSpde.Entire.HuaPickrellZeroResidual
import GLNSpde.Entire.ContourWindowGluing

/-! Glue the centered contour-window tests from the actual signed SPDE.
The shared clocks also control the two cross terms of the product at a
switch, including when both labels use the same circle. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology
open MatrixBougerol.RelativeNullAugmentation

namespace GLNSpde
open Draft

private theorem exists_hpJointCatalogueWindow_relativeTests
    {s : ℂ} {μ : PathLaw (LP (1/2))} {M : HPJetPath → Path Entire}
    (hSPDE : isSPDEMartingale Subtype.val μ (hpDrift s) 2 M)
    (roots : HPJetPath → Time → ZeroIndex → ℝ)
    (hLabels : ∀ᵐ p ∂μ.toMeasure, obeysAssumption17 p (roots p))
    (i j : ZeroIndex)
    (Y₁ Y₂ B : HPJetPath → Path ℝ)
    (hVersions : ∀ᵐ p ∂μ.toMeasure, ∀ t,
      Y₁ p t = huaPickrellZeroResidual s i t p ∧
      Y₂ p t = huaPickrellZeroResidual s j t p ∧
      B p t = huaPickrellZeroBracket i j t p)
    (K n k : ℕ) (hk : k ≤ K) (T : Time) (C : ℝ≥0) :
    let F := relativeFiltration μ.toMeasure pathFiltration
    let margins := huaPickrellJointContourCatalogue i j
    let L := hpJointContourSpectralRadius i j K
    let τ := hpCompactJetStop s L C (fun _ => 1) T
    let E := hpCatalogueWindowEvent margins K n k T τ (hpCompactJetStartEvent s L C (fun _ => 1))
    let a := hpCatalogueWindowStart margins K n T τ
    let b := hpCatalogueWindowStop margins K n T τ
    ∃ U V W : HPJetPath → Path ℝ,
      Martingale (fun t p => U p t) F μ.toMeasure ∧
      Martingale (fun t p => V p t) F μ.toMeasure ∧
      Martingale (fun t p => W p t) F μ.toMeasure ∧
      ∀ᵐ p ∂μ.toMeasure, ∀ t,
        U p t = E.indicator (fun q => Y₁ q (b t q) - Y₁ q (a q)) p ∧
        V p t = E.indicator (fun q => Y₂ q (b t q) - Y₂ q (a q)) p ∧
        W p t = U p t * V p t - E.indicator (fun q => B q (b t q) - B q (a q)) p := by
  intro F margins L τ E a b
  obtain ⟨U₀, V₀, W₀, hU₀, hV₀, hW₀, hE₀⟩ :=
    hpSPDE_jointCatalogueWindow_zeroStoppedTests hSPDE roots hLabels i j K n k hk T C
  obtain ⟨U, V, W, hU, hV, hW, hRaw⟩ :=
    exists_hpFixedContourRootTests_continuousVersions roots i j a b E
      (hLabels.mono fun _ hp => hp.1)
      (continuous_hpCatalogueWindowStop margins K n T τ)
      U₀ V₀ W₀ hU₀ hV₀ hW₀ hE₀
  refine ⟨U, V, W, hU, hV, hW, ?_⟩
  filter_upwards [hLabels, hVersions, hRaw] with p hp hY hR t
  obtain ⟨hU, hV, hW⟩ := hR t
  rw [hpFixedContourRootResidual_eq_zeroIncrement s roots hp.1 i a b E t] at hU
  rw [hpFixedContourRootResidual_eq_zeroIncrement s roots hp.1 j a b E t] at hV
  rw [hpFixedContourRootCompensator_eq_zeroIncrement roots hp.1 i j a b E t] at hW
  by_cases he : p ∈ E
  · simpa only [indicator_of_mem he, (hY (b t p)).1, (hY (a p)).1,
      (hY (b t p)).2.1, (hY (a p)).2.1, (hY (b t p)).2.2, (hY (a p)).2.2]
      using (show _ ∧ _ ∧ _ from ⟨hU, hV, hW⟩)
  · simpa only [indicator_of_notMem he] using (show _ ∧ _ ∧ _ from ⟨hU, hV, hW⟩)

/-- The actual signed SPDE supplies an individual zero local martingale
and the compensated product of each chosen pair, in the relative null
augmentation of the chronological filtration. -/
theorem hpSPDE_zero_localTests_of_contourWindows
    {s : ℂ} {μ : PathLaw (LP (1/2))} {M : HPJetPath → Path Entire}
    (hSPDE : isSPDEMartingale Subtype.val μ (hpDrift s) 2 M) (hAss : assumption17 μ)
    (i j : ZeroIndex) (Y₁ Y₂ B : HPJetPath → Path ℝ)
    (hY₁ : StronglyAdapted (relativeFiltration μ.toMeasure pathFiltration) (fun t p => Y₁ p t))
    (hY₂ : StronglyAdapted (relativeFiltration μ.toMeasure pathFiltration) (fun t p => Y₂ p t))
    (hB : StronglyAdapted (relativeFiltration μ.toMeasure pathFiltration) (fun t p => B p t))
    (hVersions : ∀ᵐ p ∂μ.toMeasure, ∀ t,
      Y₁ p t = huaPickrellZeroResidual s i t p ∧
      Y₂ p t = huaPickrellZeroResidual s j t p ∧ B p t = huaPickrellZeroBracket i j t p) :
    let F := relativeFiltration μ.toMeasure pathFiltration
    isLocalMartingale μ.toMeasure F (fun t p => Y₁ p t) ∧
      isLocalMartingale μ.toMeasure F (fun t p => Y₁ p t * Y₂ p t - B p t) := by
  intro F
  obtain ⟨roots, hLabels⟩ := hAss
  let L := hpJointContourSpectralRadius i j
  let margins := huaPickrellJointContourCatalogue i j
  obtain ⟨C, hC⟩ := exists_hpCompactJetStop_exhaustion s L μ.toMeasure
  let τ (n : ℕ) := hpCompactJetStop s (L n) (C n : ℝ≥0) (fun _ => 1) (n : Time)
  let A (n : ℕ) := hpCompactJetStartEvent s (L n) (C n : ℝ≥0) (fun _ => 1)
  have hF : ∀ t, (pathFiltration (S := LP (1/2))) t ≤ F t :=
    le_relativeFiltration μ.toMeasure pathFiltration
  have hτ (n : ℕ) : IsStoppingTime F (fun p => (τ n p : WithTop Time)) :=
    fun t => hF t _ (isStoppingTime_hpCompactJetStop s (L n) (C n : ℝ≥0) continuous_const (n : Time) t)
  have hτEx : ∀ᵐ p ∂μ.toMeasure, Tendsto (fun n => τ n p) atTop atTop := by
    filter_upwards [hC] with p hp
    exact tendsto_natCast_atTop_atTop.congr' (hp.mono fun _ h => h.2.symm)
  have hCatEx : ∀ᵐ p ∂μ.toMeasure, Tendsto (fun K => huaPickrellCatalogueExit margins K
      (huaPickrellContourTolerance K) (K : Time) p) atTop atTop :=
    (ae_tendsto_huaPickrellJointCatalogueClocks μ ⟨roots, hLabels⟩).mono (fun _ hp => hp i j)
  have hInit : ∀ᵐ p ∂μ.toMeasure, Y₁ p 0 = 0 ∧ Y₂ p 0 = 0 ∧ B p 0 = 0 := by
    filter_upwards [hVersions] with p hp
    simpa only [huaPickrellZeroResidual_zero, huaPickrellZeroBracket_zero] using hp 0
  exact isLocalMartingale_pair_of_contourWindows F hF margins τ A hτ hτEx
    (fun _ _ h => mem_hpCompactJetStartEvent_of_stop_pos h) hCatEx Y₁ Y₂ B hY₁ hY₂ hB hInit
    (fun K n k hk => exists_hpJointCatalogueWindow_relativeTests hSPDE roots hLabels i j
      Y₁ Y₂ B hVersions K n k hk (K : Time) (C K : ℝ≥0))

/-- One set of continuous versions of all signed zero residuals and
brackets, with the exact local martingale tests obtained by gluing the
actual SPDE residues. Equal labels use the one-circle catalogue. -/
theorem exists_huaPickrellZeroLocalTests_of_SPDE
    {s : ℂ} {μ : PathLaw (LP (1/2))} {M : HPJetPath → Path Entire}
    (hSPDE : isSPDEMartingale Subtype.val μ (hpDrift s) 2 M) (hAss : assumption17 μ) :
    let F := relativeFiltration μ.toMeasure pathFiltration
    ∃ (J : ZeroIndex → HPJetPath → Path ℝ)
      (A : ZeroIndex → ZeroIndex → HPJetPath → Path ℝ),
      (∀ i, isLocalMartingale μ.toMeasure F (fun t p => J i p t)) ∧
      (∀ i j, isLocalMartingale μ.toMeasure F (fun t p => J i p t * J j p t - A i j p t)) ∧
      ∀ᵐ p ∂μ.toMeasure, ∀ t,
        (∀ i, J i p t = huaPickrellZeroResidual s i t p) ∧
        ∀ i j, A i j p t = huaPickrellZeroBracket i j t p := by
  obtain ⟨_, J, A, _, hJ, hA, hEq⟩ := exists_huaPickrellZeroProcessVersions s μ hAss
  have hTest (i j : ZeroIndex) := hpSPDE_zero_localTests_of_contourWindows hSPDE hAss i j
    (J i) (J j) (A i j) (hJ i) (hJ j) (hA i j)
    (hEq.mono fun p hp t => ⟨((hp t).1 i).2, ((hp t).1 j).2, (hp t).2 i j⟩)
  exact ⟨J, A, fun i => (hTest i i).1, fun i j => (hTest i j).2,
    hEq.mono fun _ hp t => ⟨fun i => ((hp t).1 i).2, (hp t).2⟩⟩

end GLNSpde
