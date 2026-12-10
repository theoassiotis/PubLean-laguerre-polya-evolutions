import GLNSpde.Entire.HuaPickrellFixedContourWindow
import GLNSpde.Entire.HuaPickrellSPDELogWindow
import GLNSpde.Entire.HuaPickrellSPDEJetCompactClock

/-! The actual stochastic residue on a pair of selected Cauchy contour
windows, with the geometry required only between their two clocks. -/

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped NNReal

namespace GLNSpde
open Draft

/-- Obtain the real zero and mixed compensated-product tests from the
actual Cauchy SPDE on a pair of fixed circles selected at a stopping time. -/
theorem hpSPDE_contourWindow_zeroStoppedTests
    {s : ℂ} {μ : PathLaw (LP (1/2))} {M : HPJetPath → Path Entire}
    (hSPDE : isSPDEMartingale Subtype.val μ (hpDrift s) 2 M)
    (roots : HPJetPath → Time → ZeroIndex → ℝ) (i j : ZeroIndex)
    {c₁ c₂ : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (ρ : ℝ) (hρ : 0 < ρ) (τ : HPJetPath → Time)
    (hτ : IsStoppingTime pathFiltration (fun p => (τ p : WithTop Time)))
    (T : Time) (a β : HPJetPath → Time)
    (ha : IsStoppingTime pathFiltration (fun p => (a p : WithTop Time)))
    (hβ : IsStoppingTime pathFiltration (fun p => (β p : WithTop Time)))
    (hOrder : ∀ p, a p ≤ β p) (hBound : ∀ p, β p ≤ τ p) (hHorizon : ∀ p, β p ≤ T)
    (R : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) (E : Set HPJetPath) (hE : MeasurableSet[ha.measurableSpace] E)
    (hJet : ∀ z ∈ sphere c₁ r₁ ∪ sphere c₂ r₂, ∀ w ∈ sphere c₁ r₁ ∪ sphere c₂ r₂,
      HPStoppedJetBounds s z w ρ τ)
    (hChart : ∀ᵐ p ∂μ.toMeasure, p ∈ E → ∀ u ∈ Icc (a p) (β p),
      ∀ z ∈ sphere c₁ r₁ ∪ sphere c₂ r₂,
      δ ≤ ‖(p u).val.val z‖ ∧ ‖(p u).val.val z‖ ≤ R ∧ ‖deriv (p u).val.val z‖ ≤ R ∧
        ‖deriv (deriv (p u).val.val) z‖ ≤ R)
    (hCov : ∀ᵐ p ∂μ.toMeasure, p ∈ E → ∀ u ∈ Ioc (a p) (β p),
      ∀ z ∈ sphere c₁ r₁, ∀ w ∈ sphere c₂ r₂,
      ‖covariationDensity (p u).val.val z w‖ ≤ R ∧
      ‖deriv (fun a => covariationDensity (p u).val.val a w) z‖ ≤ R ∧
      ‖deriv (covariationDensity (p u).val.val z) w‖ ≤ R ∧
      ‖deriv (fun a => deriv (covariationDensity (p u).val.val a) w) z‖ ≤ R)
    (hIsolate : ∀ᵐ p ∂μ.toMeasure, p ∈ E → ∀ u ∈ Icc (a p) (β p),
      labelsSignedZeros (p u).val (roots p u) ∧
        hpFixedContourIsolates (roots p u) i c₁ r₁ ∧ hpFixedContourIsolates (roots p u) j c₂ r₂) :
    let b (t : Time) (p : HPJetPath) := max (a p) (min t (β p))
    ∃ U V W : Time → HPJetPath → ℝ,
      Martingale U pathFiltration μ.toMeasure ∧ Martingale V pathFiltration μ.toMeasure ∧
      Martingale W pathFiltration μ.toMeasure ∧ ∀ᵐ p ∂μ.toMeasure, ∀ t,
        U t p = hpFixedContourRootResidual s id roots i a b E t p ∧
        V t p = hpFixedContourRootResidual s id roots j a b E t p ∧
        W t p = U t p * V t p - hpFixedContourRootCompensator roots i j a b E t p := by
  intro b
  have hE' (t : Time) : MeasurableSet[pathFiltration t] (E ∩ {p | a p ≤ t}) := by
    simpa only [WithTop.coe_le_coe] using ((ha.measurableSet E).mp hE).2 t
  obtain ⟨H, B, hH, hB, hBH, hBB, hEq⟩ :=
    exists_hpFixedContour_boundedWindowVersions s μ a β ha hβ hOrder E hE' c₁ c₂ r₁ r₂ δ R hδ
      (by simpa only [abs_of_nonneg hr₁, abs_of_nonneg hr₂] using hChart)
      (by simpa only [abs_of_nonneg hr₁, abs_of_nonneg hr₂] using hCov)
  have hVersion : ∀ᵐ p ∂μ.toMeasure, ∀ t,
      EqOn (H t p) (hpFixedContourLogResidual s id a b E t p)
        (sphere c₁ r₁ ∪ sphere c₂ r₂) ∧
      ∀ z ∈ sphere c₁ r₁, ∀ w ∈ sphere c₂ r₂,
        B t p z w = hpFixedContourLogCompensator id a b E t p z w := by
    simpa only [abs_of_nonneg hr₁, abs_of_nonneg hr₂] using hEq
  have hSmall (z : ℂ) (hz : z ∈ sphere c₁ r₁ ∪ sphere c₂ r₂)
      (w : ℂ) (hw : w ∈ sphere c₁ r₁ ∪ sphere c₂ r₂) :
      ∀ᵐ p ∂μ.toMeasure, p ∈ E → ∀ u ∈ Icc (a p) (β p),
      ‖hpStoppedJetProcess z w τ u p‖ ≤ (R : ℝ) ∧
      δ ≤ ‖(p u).val.val z‖ ∧ δ ≤ ‖(p u).val.val w‖ := by
    filter_upwards [hChart] with p hp he u hu
    have ha' (site : Bool) : hpJetSite z w site ∈ sphere c₁ r₁ ∪ sphere c₂ r₂ := by
      cases site <;> first | exact hz | exact hw
    have hn : ∀ site order : Bool,
        ‖hpSpectralJet order (p u).val.val (hpJetSite z w site)‖ ≤ (R : ℝ) := by
      intro site order
      have h := hp he u hu _ (ha' site)
      cases order
      · exact h.2.1
      · exact h.2.2.1
    refine ⟨(pi_norm_le_iff_of_nonneg R.coe_nonneg).mpr ?_,
      (hp he u hu z hz).1, (hp he u hu w hw).1⟩
    intro k
    change ‖complexProjection k.2.2 (hpSpectralJet k.2.1
      (p (min u (τ p))).val.val (hpJetSite z w k.1))‖ ≤ _
    rw [min_eq_left (hu.2.trans (hBound p))]
    have hReIm (d : Bool) (v : ℂ) : ‖complexProjection d v‖ ≤ ‖v‖ := by
      cases d
      · exact Complex.abs_re_le_norm v
      · exact Complex.abs_im_le_norm v
    exact (hReIm _ _).trans (hn _ _)
  have hHa (z : ℂ) : StronglyAdapted pathFiltration (fun t p => H t p z) := by
    intro t
    let : MeasurableSpace HPJetPath := pathFiltration t
    exact ((hH t).comp (measurable_id.prodMk measurable_const)).stronglyMeasurable
  have hBa (z w : ℂ) : StronglyAdapted pathFiltration (fun t p => B t p z w) := by
    intro t
    let : MeasurableSpace HPJetPath := pathFiltration t
    exact ((hB t).comp (measurable_id.prodMk
      (measurable_const : Measurable (fun _ : HPJetPath => (z,w))))).stronglyMeasurable
  have hM (z : ℂ) (hz : z ∈ sphere c₁ r₁ ∪ sphere c₂ r₂) :
      Martingale (fun t p => H t p z) pathFiltration μ.toMeasure := by
    obtain ⟨U, V, Q, hU, _, _, _, _, hEq⟩ :=
      hpSPDE_logWindow_martingaleVersions hSPDE z z ρ hρ τ hτ (hJet z hz z hz) T a β ha hβ
        hOrder hBound hHorizon (R : ℝ) δ hδ E hE (hSmall z hz z hz)
    apply hU.congr (hHa z)
    intro t
    filter_upwards [hEq, hVersion] with p hu hp
    exact (hu t).1.trans ((hp t).1 hz).symm
  have hMB (z : ℂ) (hz : z ∈ sphere c₁ r₁) (w : ℂ) (hw : w ∈ sphere c₂ r₂) :
      Martingale (fun t p => H t p z * H t p w - B t p z w) pathFiltration μ.toMeasure := by
    obtain ⟨U, V, Q, _, _, _, hUV, _, hEq⟩ :=
      hpSPDE_logWindow_martingaleVersions hSPDE z w ρ hρ τ hτ (hJet z (Or.inl hz) w (Or.inr hw))
        T a β ha hβ hOrder hBound hHorizon (R : ℝ) δ hδ E hE (hSmall z (Or.inl hz) w (Or.inr hw))
    apply hUV.congr (((hHa z).mul (hHa w)).sub (hBa z w))
    intro t
    filter_upwards [hEq, hVersion] with p hu hp
    change U t p * V t p - Q t p = H t p z * H t p w - B t p z w
    rw [(hu t).1, (hu t).2.1, (hu t).2.2, (hp t).1 (Or.inl hz), (hp t).1 (Or.inr hw),
      (hp t).2 z hz w hw]
  have h₁ (c : ℂ) (r : ℝ) (t : Time) : ∃ C : ℝ,
      ∀ p z, z ∈ sphere c |r| → ‖H t p z‖ ≤ C := by
    obtain ⟨C, hC⟩ := hBH t
    exact ⟨C, fun p z _ => hC p z⟩
  have h₂ (t : Time) : ∃ C : ℝ, ∀ p z w, z ∈ sphere c₁ |r₁| → w ∈ sphere c₂ |r₂| →
      ‖B t p z w‖ ≤ C := by
    obtain ⟨C, hC⟩ := hBB t
    exact ⟨C, fun p z w _ _ => hC p z w⟩
  refine hpFixedContour_zeroStoppedTests s id roots i j a b E hr₁ hr₂ H H B hH hH hB
    (h₁ c₁ r₁) (h₁ c₂ r₂) h₂
    (fun z hz => hM z (Or.inl (by simpa only [abs_of_nonneg hr₁] using hz)))
    (fun w hw => hM w (Or.inr (by simpa only [abs_of_nonneg hr₂] using hw)))
    (by simpa only [abs_of_nonneg hr₁, abs_of_nonneg hr₂] using hMB) ?_ ?_
  · filter_upwards [hVersion] with p hp t
    exact ⟨fun z hz => (hp t).1 (Or.inl hz), fun w hw => (hp t).1 (Or.inr hw), (hp t).2⟩
  · filter_upwards [hIsolate] with p hp t he
    have hb : b t p ≤ β p := max_le (hOrder p) (min_le_right _ _)
    exact ⟨le_max_left _ _, fun u hu => hp he u ⟨hu.1, hu.2.trans hb⟩⟩

/-- Construct the amplitude bounds from one common compact cap for a
later selected contour. The positive denominator floor is needed only
on the chosen closed window. -/
theorem hpSPDE_compactContourWindow_zeroStoppedTests
    {s : ℂ} {μ : PathLaw (LP (1/2))} {M : HPJetPath → Path Entire}
    (hSPDE : isSPDEMartingale Subtype.val μ (hpDrift s) 2 M)
    (roots : HPJetPath → Time → ZeroIndex → ℝ) (i j : ZeroIndex)
    {c₁ c₂ : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (ρ : ℝ) (hρ : 0 < ρ) (L : ℝ) (N : ℝ≥0) (T : Time)
    (hL : ∀ z ∈ sphere c₁ r₁ ∪ sphere c₂ r₂, ‖z‖ + ρ ≤ L)
    (a β : HPJetPath → Time)
    (ha : IsStoppingTime pathFiltration (fun p => (a p : WithTop Time)))
    (hβ : IsStoppingTime pathFiltration (fun p => (β p : WithTop Time)))
    (hOrder : ∀ p, a p ≤ β p)
    (hBound : ∀ p, β p ≤ hpCompactJetStop s L N (fun _ => 1) T p)
    (δ : ℝ) (hδ : 0 < δ) (E : Set HPJetPath) (hE : MeasurableSet[ha.measurableSpace] E)
    (hStart : E ⊆ hpCompactJetStartEvent s L N (fun _ => 1))
    (hFloor : ∀ᵐ p ∂μ.toMeasure, p ∈ E → ∀ u ∈ Icc (a p) (β p),
      ∀ z ∈ sphere c₁ r₁ ∪ sphere c₂ r₂, δ ≤ ‖(p u).val.val z‖)
    (hIsolate : ∀ᵐ p ∂μ.toMeasure, p ∈ E → ∀ u ∈ Icc (a p) (β p),
      labelsSignedZeros (p u).val (roots p u) ∧
        hpFixedContourIsolates (roots p u) i c₁ r₁ ∧ hpFixedContourIsolates (roots p u) j c₂ r₂) :
    let b (t : Time) (p : HPJetPath) := max (a p) (min t (β p))
    ∃ U V W : Time → HPJetPath → ℝ,
      Martingale U pathFiltration μ.toMeasure ∧ Martingale V pathFiltration μ.toMeasure ∧
      Martingale W pathFiltration μ.toMeasure ∧ ∀ᵐ p ∂μ.toMeasure, ∀ t,
        U t p = hpFixedContourRootResidual s id roots i a b E t p ∧
        V t p = hpFixedContourRootResidual s id roots j a b E t p ∧
        W t p = U t p * V t p - hpFixedContourRootCompensator roots i j a b E t p := by
  let safe : LP (1/2) → ℝ := fun _ => 1
  let τ := hpCompactJetStop s L N safe T
  have hSafe : Continuous safe := continuous_const
  have hτ : IsStoppingTime pathFiltration (fun p => (τ p : WithTop Time)) :=
    isStoppingTime_hpCompactJetStop s L N hSafe T
  have hL' (z : ℂ) (hz : z ∈ sphere c₁ r₁ ∪ sphere c₂ r₂) : ‖z‖ ≤ L :=
    (le_add_of_nonneg_right hρ.le).trans (hL z hz)
  refine hpSPDE_contourWindow_zeroStoppedTests hSPDE roots i j hr₁ hr₂ ρ hρ τ hτ T a β ha hβ
    hOrder hBound (fun p => (hBound p).trans (hpCompactJetStop_le s L N safe T p)) N δ hδ E hE
    (fun z hz w hw => hpCompactJetStop_bounds s L N hSafe T hρ.le (hL z hz) (hL w hw))
    ?_ ?_ hIsolate
  · filter_upwards [hFloor] with p hp he u hu z hz
    exact ⟨hp he u hu z hz, hpCompactJetStop_stateJets hSafe (hL' z hz) (hStart he) (hu.2.trans (hBound p))⟩
  · exact ae_of_all _ fun p _ u hu z hz w hw =>
      hpCompactJetStop_covariationJets hSafe (hL' z (Or.inl hz)) (hL' w (Or.inr hw))
        ((zero_le : 0 ≤ a p).trans_lt hu.1) (hu.2.trans (hBound p))

end GLNSpde
