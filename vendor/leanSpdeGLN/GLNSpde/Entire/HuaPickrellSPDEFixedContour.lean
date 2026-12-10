import GLNSpde.Entire.HuaPickrellStoppedLogIto
import GLNSpde.Entire.HuaPickrellFixedContourFields

/-! On one pair of bounded fixed zero windows, feed the logarithmic
equation obtained from the actual SPDE into the stochastic residues. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Metric
open scoped NNReal

namespace GLNSpde
open Draft

/-- Stochastic residues of the actual Cauchy SPDE on two fixed circles
from time zero to a common bounded chart stop. The jointly measurable
versions are required only for contour integration; their martingale
identities follow from the supplied SPDE. -/
theorem hpSPDE_fixedContour_zeroStoppedTests_of_versions
    {s : ℂ} {μ : PathLaw (LP (1/2))} {M : HPJetPath → Path Entire}
    (hSPDE : isSPDEMartingale Subtype.val μ (hpDrift s) 2 M)
    (roots : HPJetPath → Time → ZeroIndex → ℝ) (i j : ZeroIndex)
    {c₁ c₂ : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (ρ : ℝ) (hρ : 0 < ρ) (τ : HPJetPath → Time)
    (hτ : IsStoppingTime pathFiltration (fun p => (τ p : WithTop Time)))
    (R δ : ℝ) (hδ : 0 < δ) (E : Set HPJetPath) (hE : MeasurableSet[pathFiltration 0] E)
    (hJet : ∀ z ∈ sphere c₁ r₁ ∪ sphere c₂ r₂, ∀ w ∈ sphere c₁ r₁ ∪ sphere c₂ r₂,
      HPStoppedJetBounds s z w ρ τ)
    (hChart : ∀ z ∈ sphere c₁ r₁ ∪ sphere c₂ r₂, ∀ w ∈ sphere c₁ r₁ ∪ sphere c₂ r₂,
      ∀ᵐ p ∂μ.toMeasure, p ∈ E → ∀ t : Time,
      ‖hpStoppedJetProcess z w τ t p‖ ≤ R ∧
      δ ≤ ‖(p (min t (τ p))).val.val z‖ ∧ δ ≤ ‖(p (min t (τ p))).val.val w‖)
    (H : Time → HPJetPath → ℂ → ℂ) (B : Time → HPJetPath → ℂ → ℂ → ℂ)
    (hH : ∀ t, @Measurable (HPJetPath × ℂ) ℂ ((pathFiltration t).prod inferInstance) inferInstance
      (fun q => H t q.1 q.2))
    (hB : ∀ t, @Measurable (HPJetPath × (ℂ × ℂ)) ℂ ((pathFiltration t).prod inferInstance) inferInstance
      (fun q => B t q.1 q.2.1 q.2.2))
    (hBoundH : ∀ t, ∃ C : ℝ, ∀ p z, z ∈ sphere c₁ r₁ ∪ sphere c₂ r₂ → ‖H t p z‖ ≤ C)
    (hBoundB : ∀ t, ∃ C : ℝ, ∀ p z w, z ∈ sphere c₁ r₁ → w ∈ sphere c₂ r₂ → ‖B t p z w‖ ≤ C)
    (hVersion : ∀ᵐ p ∂μ.toMeasure, ∀ t,
      EqOn (H t p) (hpFixedContourLogResidual s id (fun _ => 0) (fun t p => min t (τ p)) E t p)
        (sphere c₁ r₁ ∪ sphere c₂ r₂) ∧
      ∀ z ∈ sphere c₁ r₁, ∀ w ∈ sphere c₂ r₂,
        B t p z w = hpFixedContourLogCompensator id (fun _ => 0) (fun t p => min t (τ p)) E t p z w)
    (hIsolate : ∀ᵐ p ∂μ.toMeasure, ∀ t, p ∈ E →
      ∀ u ≤ min t (τ p), labelsSignedZeros (p u).val (roots p u) ∧
        hpFixedContourIsolates (roots p u) i c₁ r₁ ∧ hpFixedContourIsolates (roots p u) j c₂ r₂) :
    let a : HPJetPath → Time := fun _ => 0
    let b (t : Time) (p : HPJetPath) := min t (τ p)
    ∃ U V W : Time → HPJetPath → ℝ,
      Martingale U pathFiltration μ.toMeasure ∧ Martingale V pathFiltration μ.toMeasure ∧
      Martingale W pathFiltration μ.toMeasure ∧ ∀ᵐ p ∂μ.toMeasure, ∀ t,
        U t p = hpFixedContourRootResidual s id roots i a b E t p ∧
        V t p = hpFixedContourRootResidual s id roots j a b E t p ∧
        W t p = U t p * V t p - hpFixedContourRootCompensator roots i j a b E t p := by
  intro a b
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
      hpSPDE_stoppedLogDerivative_martingaleVersions hSPDE z z ρ hρ τ hτ (hJet z hz z hz)
        R δ hδ E hE (hChart z hz z hz)
    apply hU.congr (hHa z)
    intro t
    filter_upwards [hEq, hVersion] with p hu hp
    exact (hu t).1.trans ((hp t).1 hz).symm
  have hMB (z : ℂ) (hz : z ∈ sphere c₁ r₁) (w : ℂ) (hw : w ∈ sphere c₂ r₂) :
      Martingale (fun t p => H t p z * H t p w - B t p z w) pathFiltration μ.toMeasure := by
    obtain ⟨U, V, Q, _, _, _, hUV, _, hEq⟩ :=
      hpSPDE_stoppedLogDerivative_martingaleVersions hSPDE z w ρ hρ τ hτ
        (hJet z (Or.inl hz) w (Or.inr hw)) R δ hδ E hE (hChart z (Or.inl hz) w (Or.inr hw))
    apply hUV.congr (((hHa z).mul (hHa w)).sub (hBa z w))
    intro t
    filter_upwards [hEq, hVersion] with p hu hp
    change U t p * V t p - Q t p = H t p z * H t p w - B t p z w
    rw [(hu t).1, (hu t).2.1, (hu t).2.2, (hp t).1 (Or.inl hz), (hp t).1 (Or.inr hw),
      (hp t).2 z hz w hw]
  have h₁ (t : Time) : ∃ C : ℝ, ∀ p z, z ∈ sphere c₁ |r₁| → ‖H t p z‖ ≤ C := by
    obtain ⟨C, hC⟩ := hBoundH t
    exact ⟨C, fun p z hz => hC p z (Or.inl (by simpa only [abs_of_nonneg hr₁] using hz))⟩
  have h₂ (t : Time) : ∃ C : ℝ, ∀ p w, w ∈ sphere c₂ |r₂| → ‖H t p w‖ ≤ C := by
    obtain ⟨C, hC⟩ := hBoundH t
    exact ⟨C, fun p w hw => hC p w (Or.inr (by simpa only [abs_of_nonneg hr₂] using hw))⟩
  refine hpFixedContour_zeroStoppedTests s id roots i j a b E hr₁ hr₂ H H B hH hH hB h₁ h₂
    (by simpa only [abs_of_nonneg hr₁, abs_of_nonneg hr₂] using hBoundB)
    (fun z hz => hM z (Or.inl (by simpa only [abs_of_nonneg hr₁] using hz)))
    (fun w hw => hM w (Or.inr (by simpa only [abs_of_nonneg hr₂] using hw)))
    (by simpa only [abs_of_nonneg hr₁, abs_of_nonneg hr₂] using hMB) ?_ ?_
  · filter_upwards [hVersion] with p hp t
    exact ⟨fun z hz => (hp t).1 (Or.inl hz), fun w hw => (hp t).1 (Or.inr hw), (hp t).2⟩
  · filter_upwards [hIsolate] with p hp t he
    exact ⟨zero_le, fun u hu => hp t he u hu.2⟩

/-- Fixed-circle residues from the actual entire SPDE and one bounded
chart, with the real diagonal compensator in (69). The contour field
versions are constructed in the original raw path filtration. -/
theorem hpSPDE_fixedContour_zeroStoppedTests
    {s : ℂ} {μ : PathLaw (LP (1/2))} {M : HPJetPath → Path Entire}
    (hSPDE : isSPDEMartingale Subtype.val μ (hpDrift s) 2 M)
    (roots : HPJetPath → Time → ZeroIndex → ℝ) (i j : ZeroIndex)
    {c₁ c₂ : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (ρ : ℝ) (hρ : 0 < ρ) (τ : HPJetPath → Time)
    (hτ : IsStoppingTime pathFiltration (fun p => (τ p : WithTop Time)))
    (R : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) (E : Set HPJetPath) (hE : MeasurableSet[pathFiltration 0] E)
    (hJet : ∀ z ∈ sphere c₁ r₁ ∪ sphere c₂ r₂, ∀ w ∈ sphere c₁ r₁ ∪ sphere c₂ r₂,
      HPStoppedJetBounds s z w ρ τ)
    (hChart : ∀ᵐ p ∂μ.toMeasure, p ∈ E → ∀ u ≤ τ p, ∀ z ∈ sphere c₁ r₁ ∪ sphere c₂ r₂,
      δ ≤ ‖(p u).val.val z‖ ∧ ‖(p u).val.val z‖ ≤ R ∧ ‖deriv (p u).val.val z‖ ≤ R ∧
        ‖deriv (deriv (p u).val.val) z‖ ≤ R)
    (hCov : ∀ᵐ p ∂μ.toMeasure, p ∈ E → ∀ u, 0 < u → u ≤ τ p →
      ∀ z ∈ sphere c₁ r₁, ∀ w ∈ sphere c₂ r₂,
      ‖covariationDensity (p u).val.val z w‖ ≤ R ∧
      ‖deriv (fun a => covariationDensity (p u).val.val a w) z‖ ≤ R ∧
      ‖deriv (covariationDensity (p u).val.val z) w‖ ≤ R ∧
      ‖deriv (fun a => deriv (covariationDensity (p u).val.val a) w) z‖ ≤ R)
    (hIsolate : ∀ᵐ p ∂μ.toMeasure, ∀ t, p ∈ E →
      ∀ u ≤ min t (τ p), labelsSignedZeros (p u).val (roots p u) ∧
        hpFixedContourIsolates (roots p u) i c₁ r₁ ∧ hpFixedContourIsolates (roots p u) j c₂ r₂) :
    let a : HPJetPath → Time := fun _ => 0
    let b (t : Time) (p : HPJetPath) := min t (τ p)
    ∃ U V W : Time → HPJetPath → ℝ,
      Martingale U pathFiltration μ.toMeasure ∧ Martingale V pathFiltration μ.toMeasure ∧
      Martingale W pathFiltration μ.toMeasure ∧ ∀ᵐ p ∂μ.toMeasure, ∀ t,
        U t p = hpFixedContourRootResidual s id roots i a b E t p ∧
        V t p = hpFixedContourRootResidual s id roots j a b E t p ∧
        W t p = U t p * V t p - hpFixedContourRootCompensator roots i j a b E t p := by
  obtain ⟨H, B, hH, hB, hBH, hBB, hVersion⟩ :=
    exists_hpFixedContour_boundedJetVersions s μ τ hτ E hE c₁ c₂ r₁ r₂ δ R hδ
      (by simpa only [abs_of_nonneg hr₁, abs_of_nonneg hr₂] using hChart)
      (by simpa only [abs_of_nonneg hr₁, abs_of_nonneg hr₂] using hCov)
  have hSmall (z : ℂ) (hz : z ∈ sphere c₁ r₁ ∪ sphere c₂ r₂)
      (w : ℂ) (hw : w ∈ sphere c₁ r₁ ∪ sphere c₂ r₂) :
      ∀ᵐ p ∂μ.toMeasure, p ∈ E → ∀ t : Time,
      ‖hpStoppedJetProcess z w τ t p‖ ≤ (R : ℝ) ∧
      δ ≤ ‖(p (min t (τ p))).val.val z‖ ∧ δ ≤ ‖(p (min t (τ p))).val.val w‖ := by
    filter_upwards [hChart] with p hp hE t
    have ha (site : Bool) : hpJetSite z w site ∈ sphere c₁ r₁ ∪ sphere c₂ r₂ := by
      cases site <;> first | exact hz | exact hw
    have hn : ∀ site order : Bool,
        ‖hpSpectralJet order (p (min t (τ p))).val.val (hpJetSite z w site)‖ ≤ (R : ℝ) := by
      intro site order
      have h := hp hE (min t (τ p)) (min_le_right _ _) _ (ha site)
      cases order
      · exact h.2.1
      · exact h.2.2.1
    refine ⟨(pi_norm_le_iff_of_nonneg R.coe_nonneg).mpr ?_,
      (hp hE _ (min_le_right _ _) z hz).1, (hp hE _ (min_le_right _ _) w hw).1⟩
    intro i
    change ‖complexProjection i.2.2 (hpSpectralJet i.2.1
      (p (min t (τ p))).val.val (hpJetSite z w i.1))‖ ≤ _
    have hReIm (b : Bool) (v : ℂ) : ‖complexProjection b v‖ ≤ ‖v‖ := by
      cases b
      · exact Complex.abs_re_le_norm v
      · exact Complex.abs_im_le_norm v
    exact (hReIm _ _).trans (hn _ _)
  exact hpSPDE_fixedContour_zeroStoppedTests_of_versions hSPDE roots i j hr₁ hr₂ ρ hρ τ hτ
    (R : ℝ) δ hδ E hE hJet hSmall H B hH hB
    (fun t => let ⟨C, hC⟩ := hBH t; ⟨C, fun p z _ => hC p z⟩)
    (fun t => let ⟨C, hC⟩ := hBB t; ⟨C, fun p z w _ _ => hC p z w⟩)
    (by simpa only [abs_of_nonneg hr₁, abs_of_nonneg hr₂] using hVersion) hIsolate

end GLNSpde
