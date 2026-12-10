import GLNSpde.Entire.HuaPickrellSPDEContourWindow
import GLNSpde.Entire.HuaPickrellMovingContourClocksAssembly
import GLNSpde.Entire.ContourWindowClocks

/-! An actual pair of rational catalogue contours, selected at a raw
stopping time, receives the signed Cauchy stochastic residue theorem. -/

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped NNReal

namespace GLNSpde
open Draft

private theorem hpDiskIsolates_implies_fixedContourIsolates
    {p : HPJetPath} {roots : Time → ZeroIndex → ℝ} {i : ZeroIndex} {t : Time}
    {c : ℂ} {r : ℝ} (h : labelsSignedZeros (p t).val (roots t))
    (hIso : huaPickrellDiskIsolatesZero p roots i t c r) :
    hpFixedContourIsolates (roots t) i c r := by
  refine ⟨hIso.1, fun k hki hClose => hIso.2.2.2 _ hClose ?_ ?_⟩
  · exact fun he => hki (injective_hpContourRoots h (Complex.ofReal_injective he))
  · exact (h.2.2.2.2.1 _).mpr ⟨k, rfl⟩


/-- Two circles can use any common catalogue satisfying the modulus and
root isolation tests. The same circle is permitted for both entries. -/
theorem hpSPDE_catalogueWindow_zeroStoppedTests
    {s : ℂ} {μ : PathLaw (LP (1/2))} {M : HPJetPath → Path Entire}
    (hSPDE : isSPDEMartingale Subtype.val μ (hpDrift s) 2 M)
    (roots : HPJetPath → Time → ZeroIndex → ℝ)
    (hLabels : ∀ᵐ p ∂μ.toMeasure, obeysAssumption17 p (roots p))
    (i j : ZeroIndex) (margins : ℕ → C(LP (1/2), ℝ)) (K n k : ℕ) (T : Time)
    (ρ : ℝ) (hρ : 0 < ρ) (L : ℝ) (N : ℝ≥0)
    {c₁ c₂ : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hL : ∀ z ∈ sphere c₁ r₁ ∪ sphere c₂ r₂, ‖z‖ + ρ ≤ L)
    (hGeometry : ∀ p : HPJetPath,
      let ε := huaPickrellContourTolerance K
      let σ m := huaPickrellLocalContourSwitchTimes margins K ε T m p
      huaPickrellContourSwitchIndex margins K ε T n p = k →
      σ n < σ (n+1) → ∀ u ∈ Icc (σ n) (σ (n+1)),
      (∀ z ∈ sphere c₁ r₁ ∪ sphere c₂ r₂, ε ≤ ‖(p u).1.1 z‖) ∧
      (labelsSignedZeros (p u).1 (roots p u) →
        huaPickrellDiskIsolatesZero p (roots p) i u c₁ r₁ ∧
        huaPickrellDiskIsolatesZero p (roots p) j u c₂ r₂)) :
    let τ := hpCompactJetStop s L N (fun _ => 1) T
    let E := hpCatalogueWindowEvent margins K n k T τ (hpCompactJetStartEvent s L N (fun _ => 1))
    let a := hpCatalogueWindowStart margins K n T τ
    let b := hpCatalogueWindowStop margins K n T τ
    ∃ U V W : Time → HPJetPath → ℝ,
      Martingale U pathFiltration μ.toMeasure ∧ Martingale V pathFiltration μ.toMeasure ∧
      Martingale W pathFiltration μ.toMeasure ∧ ∀ᵐ p ∂μ.toMeasure, ∀ t,
        U t p = hpFixedContourRootResidual s id roots i a b E t p ∧
        V t p = hpFixedContourRootResidual s id roots j a b E t p ∧
        W t p = U t p * V t p - hpFixedContourRootCompensator roots i j a b E t p := by
  intro τ E a b
  let ε := huaPickrellContourTolerance K
  let σ (n : ℕ) := huaPickrellLocalContourSwitchTimes margins K ε T n
  let r := huaPickrellContourSwitchTimes margins K ε T n
  let cat := huaPickrellCatalogueExit margins K ε T
  let β (p : HPJetPath) := min (σ (n+1) p) (τ p)
  have hWall : IsStoppingTime pathFiltration (fun p => (τ p : WithTop Time)) :=
    isStoppingTime_hpCompactJetStop s L N continuous_const T
  have hσ (m : ℕ) : IsStoppingTime pathFiltration (fun p => (σ m p : WithTop Time)) :=
    isStoppingTime_huaPickrellLocalContourSwitchTimes margins K ε T m
  have ha : IsStoppingTime pathFiltration (fun p => (a p : WithTop Time)) := by
    simpa only [a, hpCatalogueWindowStart, WithTop.coe_min] using (hσ n).min hWall
  have hβ : IsStoppingTime pathFiltration (fun p => (β p : WithTop Time)) := by
    simpa only [β, WithTop.coe_min] using (hσ (n+1)).min hWall
  have hOrder (p : HPJetPath) : a p ≤ β p :=
    min_le_min_right _ (monotone_huaPickrellLocalContourSwitchTimes margins K ε T p (Nat.le_succ n))
  have hE : MeasurableSet[ha.measurableSpace] E :=
    measurableSet_hpCatalogueWindowEvent margins K n k T τ hWall _
      (measurableSet_hpCompactJetStartEvent s L N continuous_const)
  have huData (p : HPJetPath) (he : p ∈ E) (u : Time) (hu : u ∈ Icc (a p) (β p)) :
      σ n p < σ (n+1) p ∧ u ∈ Icc (σ n p) (σ (n+1) p) ∧
        huaPickrellContourSwitchIndex margins K ε T n p = k := by
    have hStartEq : a p = σ n p := min_eq_left he.2
    exact ⟨he.1.1.2, ⟨hStartEq ▸ hu.1, hu.2.trans (min_le_left _ _)⟩, he.1.1.1.1⟩

  refine hpSPDE_compactContourWindow_zeroStoppedTests hSPDE roots i j hr₁ hr₂
    ρ hρ L N T hL a β ha hβ hOrder (fun p => min_le_right _ _)
    ε (huaPickrellContourTolerance_pos K) E hE (fun _ he => he.1.2) ?_ ?_
  · apply ae_of_all
    intro p he u hu
    obtain ⟨hAct, huw, hSel⟩ := huData p he u hu
    exact (hGeometry p hSel hAct u huw).1
  · filter_upwards [hLabels] with p hp he u hu
    obtain ⟨hAct, huw, hSel⟩ := huData p he u hu
    obtain ⟨hi, hj⟩ := (hGeometry p hSel hAct u huw).2 (hp.1 u)
    exact ⟨hp.1 u, hpDiskIsolates_implies_fixedContourIsolates (hp.1 u) hi,
      hpDiskIsolates_implies_fixedContourIsolates (hp.1 u) hj⟩

/-- Each selected pair of rational contours on an active catalogue
window gives actual signed zero martingales and their real compensated
product. The source of the label event is Assumption 1.7. -/
theorem hpSPDE_pairCatalogueWindow_zeroStoppedTests
    {s : ℂ} {μ : PathLaw (LP (1/2))} {M : HPJetPath → Path Entire}
    (hSPDE : isSPDEMartingale Subtype.val μ (hpDrift s) 2 M)
    (roots : HPJetPath → Time → ZeroIndex → ℝ)
    (hLabels : ∀ᵐ p ∂μ.toMeasure, obeysAssumption17 p (roots p))
    (i j : ZeroIndex) (K n k : ℕ) (T : Time) (ρ : ℝ) (hρ : 0 < ρ) (L : ℝ) (N : ℝ≥0)
    (hL :
      let CD := huaPickrellContourEnumeration (HuaPickrellRationalContour × HuaPickrellRationalContour) k
      ∀ z ∈ sphere (huaPickrellContourCenter i CD.1) (huaPickrellContourRadius CD.1) ∪
          sphere (huaPickrellContourCenter j CD.2) (huaPickrellContourRadius CD.2), ‖z‖ + ρ ≤ L) :
    let margins := huaPickrellPairContourCatalogue i j
    let ε := huaPickrellContourTolerance K
    let σ (n : ℕ) := huaPickrellLocalContourSwitchTimes margins K ε T n
    let r := huaPickrellContourSwitchTimes margins K ε T n
    let cat := huaPickrellCatalogueExit margins K ε T
    let τ := hpCompactJetStop s L N (fun _ => 1) T
    let E := ({p | huaPickrellContourSwitchIndex margins K ε T n p = k} ∩ {p | r p ≤ cat p} ∩
      {p | σ n p < σ (n+1) p} ∩ hpCompactJetStartEvent s L N (fun _ => 1)) ∩ {p | σ n p ≤ τ p}
    let a (p : HPJetPath) := min (σ n p) (τ p)
    let β (p : HPJetPath) := min (σ (n+1) p) (τ p)
    let b (t : Time) (p : HPJetPath) := max (a p) (min t (β p))
    ∃ U V W : Time → HPJetPath → ℝ,
      Martingale U pathFiltration μ.toMeasure ∧ Martingale V pathFiltration μ.toMeasure ∧
      Martingale W pathFiltration μ.toMeasure ∧ ∀ᵐ p ∂μ.toMeasure, ∀ t,
        U t p = hpFixedContourRootResidual s id roots i a b E t p ∧
        V t p = hpFixedContourRootResidual s id roots j a b E t p ∧
        W t p = U t p * V t p - hpFixedContourRootCompensator roots i j a b E t p := by
  intro margins ε σ r cat τ E a β b
  let CD := huaPickrellContourEnumeration (HuaPickrellRationalContour × HuaPickrellRationalContour) k
  refine hpSPDE_catalogueWindow_zeroStoppedTests hSPDE roots hLabels i j margins K n k T ρ hρ L N
    (huaPickrellContourRadius_pos CD.1).le (huaPickrellContourRadius_pos CD.2).le hL ?_
  intro p
  dsimp only
  intro hSel hAct u hu
  constructor
  · have hFloor := huaPickrellPairLocalContourSwitch_floor
      (p := p) (i := i) (j := j) (T := T) (N := K) (n := n) (u := u) hAct hu
    change huaPickrellContourSwitchIndex (huaPickrellPairContourCatalogue i j) K
      (huaPickrellContourTolerance K) T n p = k at hSel
    rw [hSel] at hFloor
    exact fun z hz => hz.elim (hFloor.1 z) (hFloor.2 z)
  · intro h
    have hIso := huaPickrellPairLocalContourSwitch_isolates (i := i) (j := j) (T := T)
      (N := K) (n := n) h hAct hu
    change huaPickrellContourSwitchIndex (huaPickrellPairContourCatalogue i j) K
      (huaPickrellContourTolerance K) T n p = k at hSel
    rw [hSel] at hIso
    exact ⟨hIso.1, hIso.2.1⟩

end GLNSpde
