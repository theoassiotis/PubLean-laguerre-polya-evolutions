import GLNSpde.Entire.GLFixedContourFromWindow
import GLNSpde.Entire.GLContourJetClock
import GLNSpde.Entire.GLNonrealSelectedLogarithmicTests

/-! A common amplitude clock expands circular nonvanishing on the
selected GL time window to a bounded open collar. -/

noncomputable section

open Complex Filter MeasureTheory Metric ProbabilityTheory Set
open scoped NNReal Topology

namespace GLNSpde
open Draft

/-- The collar contains the contour and has a deterministic positive width. -/
def glContourOpenCollar (c : ℂ) (r e : ℝ) : Set ℂ :=
  ⋃ u : sphere c |r|, ball (u : ℂ) e

theorem isOpen_glContourOpenCollar (c : ℂ) (r e : ℝ) :
    IsOpen (glContourOpenCollar c r e) := isOpen_iUnion (fun _ => isOpen_ball)

theorem sphere_subset_glContourOpenCollar {c : ℂ} {r e : ℝ} (he : 0 < e) :
    sphere c |r| ⊆ glContourOpenCollar c r e := by
  intro z hz
  exact mem_iUnion.mpr ⟨⟨z,hz⟩, mem_ball_self he⟩

theorem norm_le_of_mem_glContourOpenCollar {c z : ℂ} {r e : ℝ}
    (hz : z ∈ glContourOpenCollar c r e) : ‖z‖ ≤ ‖c‖ + |r| + e := by
  obtain ⟨u,hu⟩ := mem_iUnion.mp hz
  have h₁ : ‖z - (u : ℂ)‖ ≤ e := by
    rw [← dist_eq_norm]
    exact (mem_ball.mp hu).le
  have h₂ : ‖(u : ℂ)‖ ≤ ‖c‖ + |r| := norm_le_center_add_radius u.property
  calc
    ‖z‖ = ‖(z-(u : ℂ))+(u : ℂ)‖ := by rw [sub_add_cancel]
    _ ≤ ‖z-(u : ℂ)‖ + ‖(u : ℂ)‖ := norm_add_le _ _
    _ ≤ e + (‖c‖ + |r|) := add_le_add h₁ h₂
    _ = _ := add_comm _ _

/-- The collar radius is chosen from the lower bound on the circle
and the upper derivative bound on the common spectral ball. -/
def glContourCollarWidth (δ : ℝ) (N : ℝ≥0) : ℝ :=
  min 1 (δ / (2 * ((N : ℝ) + 1)))

theorem glContourCollarWidth_pos {δ : ℝ} (hδ : 0 < δ) (N : ℝ≥0) :
    0 < glContourCollarWidth δ N := by
  unfold glContourCollarWidth
  exact lt_min (by norm_num) (div_pos hδ (by positivity))

theorem glContourCollarWidth_le_one (δ : ℝ) (N : ℝ≥0) :
    glContourCollarWidth δ N ≤ 1 := min_le_left _ _

theorem glContourCollarWidth_mul_le_half {δ : ℝ} (hδ : 0 < δ) (N : ℝ≥0) :
    (N : ℝ) * glContourCollarWidth δ N ≤ δ / 2 := by
  let e := glContourCollarWidth δ N
  have he₀ : 0 ≤ e := (glContourCollarWidth_pos hδ N).le
  have he : e ≤ δ / (2 * ((N : ℝ) + 1)) := min_le_right _ _
  have hN : 0 < (N : ℝ) + 1 := by positivity
  calc
    (N : ℝ) * e ≤ ((N : ℝ) + 1) * e := by gcongr; exact le_add_of_nonneg_right zero_le_one
    _ ≤ ((N : ℝ) + 1) * (δ / (2 * ((N : ℝ) + 1))) := mul_le_mul_of_nonneg_left he hN.le
    _ = δ / 2 := by field_simp [hN.ne']

/-- A modulus floor on a circle extends to its deterministic open
collar by the derivative estimate on the convex spectral ball. -/
theorem glContourOpenCollar_modulus_ge (f : Entire) {c z : ℂ} {r L δ : ℝ} (N : ℝ≥0)
    (hδ : 0 < δ) (hL : ‖c‖ + |r| + 1 ≤ L)
    (hF : ∀ u ∈ sphere c |r|, δ ≤ ‖f.val u‖)
    (hD : ∀ u : ℂ, ‖u‖ ≤ L → ‖deriv f.val u‖ ≤ (N : ℝ))
    (hz : z ∈ glContourOpenCollar c r (glContourCollarWidth δ N)) :
    δ / 2 ≤ ‖f.val z‖ := by
  obtain ⟨u, hu⟩ := mem_iUnion.mp hz
  have hUL : (u : ℂ) ∈ closedBall (0 : ℂ) L := by
    rw [mem_closedBall, dist_zero_right]
    exact (norm_le_center_add_radius u.property).trans
      ((le_add_of_nonneg_right zero_le_one).trans hL)
  have hZL : z ∈ closedBall (0 : ℂ) L := by
    rw [mem_closedBall, dist_zero_right]
    exact (norm_le_of_mem_glContourOpenCollar hz).trans
      ((add_le_add le_rfl (glContourCollarWidth_le_one δ N)).trans hL)
  have hM : ‖f.val z - f.val u‖ ≤ (N : ℝ) * ‖z-(u : ℂ)‖ :=
    (convex_closedBall (0 : ℂ) L).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => f.property x) (fun x hx => hD x (by simpa only [mem_closedBall, dist_zero_right] using hx)) hUL hZL
  have hNear : ‖z-(u : ℂ)‖ ≤ glContourCollarWidth δ N := by
    rw [← dist_eq_norm]
    exact (mem_ball.mp hu).le
  have hHalf := hM.trans ((mul_le_mul_of_nonneg_left hNear N.coe_nonneg).trans
    (glContourCollarWidth_mul_le_half hδ N))
  have hTri : ‖f.val u‖ ≤ ‖f.val z‖ + ‖f.val z - f.val u‖ := by
    rw [norm_sub_rev]
    linarith only [norm_sub_norm_le (f.val u) (f.val z)]
  linarith only [hF _ u.property,hTri,hHalf]


local notation "glμ[" θ "," v "]" =>
  (positiveCanonicalPathLaw (glBoundaryPathFamily θ v) : Measure (Path LPPlus))

/-- An actual GL zero martingale pair on the selected stopped contour
window. The two nonreal hypotheses are discharged by the checked
centered logarithmic window tests. -/
theorem glFixedContour_zeroStoppedTests_of_boundedWindow
    (θ : ℝ) (v : UpsilonPlus) (i j : ℕ)
    (a β : Path LPPlus → Time)
    (ha : IsStoppingTime pathFiltration (fun p => (a p : WithTop Time)))
    (hβ : IsStoppingTime pathFiltration (fun p => (β p : WithTop Time)))
    (haβ : ∀ p, a p ≤ β p) (T : Time) (hβT : ∀ p, β p ≤ T)
    (E : Set (Path LPPlus)) (hE : MeasurableSet[ha.measurableSpace] E)
    {c₁ c₂ : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    (hSphere₁ : sphere c₁ |r₁| ⊆ U) (hSphere₂ : sphere c₂ |r₂| ⊆ V)
    (δ : ℝ) (R Z : ℝ≥0) (hδ : 0 < δ) (hZ : ∀ z ∈ U ∪ V, ‖z‖ ≤ (Z : ℝ))
    (hChart : ∀ᵐ p ∂glμ[θ,v], p ∈ E → ∀ u ∈ Icc (a p) (β p),
      ∀ z ∈ U ∪ V, δ ≤ ‖(p u).val.val z‖ ∧ ‖(p u).val.val z‖ ≤ (R : ℝ) ∧
        ‖deriv (p u).val.val z‖ ≤ (R : ℝ) ∧ ‖deriv (deriv (p u).val.val) z‖ ≤ (R : ℝ))
    (hCov : ∀ᵐ p ∂glμ[θ,v], p ∈ E → ∀ u ∈ Ioc (a p) (β p),
      ∀ z ∈ U, ∀ w ∈ V,
      ‖covariationDensity (p u).val.val z w‖ ≤ (R : ℝ) ∧
      ‖deriv (fun x => covariationDensity (p u).val.val x w) z‖ ≤ (R : ℝ) ∧
      ‖deriv (covariationDensity (p u).val.val z) w‖ ≤ (R : ℝ) ∧
      ‖deriv (fun x => deriv (covariationDensity (p u).val.val x) w) z‖ ≤ (R : ℝ))
    (hIsolate : ∀ᵐ p ∂glμ[θ,v], p ∈ E → ∀ q ∈ Icc (a p) (β p),
      strictPositive (positiveCanonicalHomeomorph.symm (p q)).val.1 ∧
        glPositiveDiskIsolatesZero p i q c₁ r₁ ∧ glPositiveDiskIsolatesZero p j q c₂ r₂) :
    let b (t : Time) (p : Path LPPlus) := max (a p) (min t (β p))
    ∃ Y Z W : Time → Path LPPlus → ℝ, Martingale Y pathFiltration glμ[θ,v] ∧
      Martingale Z pathFiltration glμ[θ,v] ∧ Martingale W pathFiltration glμ[θ,v] ∧
      ∀ᵐ p ∂glμ[θ,v], ∀ t,
        Y t p = glFixedContourRootResidual θ id i a b E t p ∧
        Z t p = glFixedContourRootResidual θ id j a b E t p ∧
        W t p = Y t p * Z t p - glFixedContourRootCompensator id i j a b E t p := by
  exact glFixedContour_zeroStoppedTests_of_window_nonreal θ v i j a β ha hβ haβ T hβT E hE
    hr₁ hr₂ hU hV hSphere₁ hSphere₂ δ R Z hδ hZ hChart hCov hIsolate
    (fun z _ hz C hC hB => glNonrealSelectedLogResidual_martingale θ v z hz
      T a β ha hβ haβ hβT E hE C hC hB)
    (fun z _ w _ hz hw C D hC hD hB =>
      (glNonrealSelectedLogarithmicTests_martingale θ v z w hz hw T a β ha hβ haβ hβT E hE
        C C D hC hC hD hB).2.2)

set_option maxHeartbeats 1000000 in
/-- Actual selected GL contour tests under a compact spectral amplitude
stop. The lower bounds on the circles are converted to bounded open
collars on the closed active time interval. -/
theorem glFixedContour_zeroStoppedTests_of_compactWindow
    (θ : ℝ) (v : UpsilonPlus) (i j : ℕ) (a β : Path LPPlus → Time)
    (ha : IsStoppingTime pathFiltration (fun p => (a p : WithTop Time)))
    (hβ : IsStoppingTime pathFiltration (fun p => (β p : WithTop Time)))
    (haβ : ∀ p, a p ≤ β p) {T : Time} (L N : ℝ≥0)
    (hβτ : ∀ p, β p ≤ glCompactJetStop L N T p)
    (E : Set (Path LPPlus)) (hE : MeasurableSet[ha.measurableSpace] E)
    {c₁ c₂ : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hL₁ : ‖c₁‖ + |r₁| + 1 ≤ (L : ℝ)) (hL₂ : ‖c₂‖ + |r₂| + 1 ≤ (L : ℝ))
    (δ : ℝ) (hδ : 0 < δ)
    (hStart : ∀ᵐ p ∂glμ[θ,v], p ∈ E → p ∈ glCompactJetStartEvent L N)
    (hFloor : ∀ᵐ p ∂glμ[θ,v], p ∈ E → ∀ u ∈ Icc (a p) (β p),
      ∀ z ∈ sphere c₁ |r₁| ∪ sphere c₂ |r₂|, δ ≤ ‖(p u).val.val z‖)
    (hIsolate : ∀ᵐ p ∂glμ[θ,v], p ∈ E → ∀ q ∈ Icc (a p) (β p),
      strictPositive (positiveCanonicalHomeomorph.symm (p q)).val.1 ∧
        glPositiveDiskIsolatesZero p i q c₁ r₁ ∧ glPositiveDiskIsolatesZero p j q c₂ r₂) :
    let b (t : Time) (p : Path LPPlus) := max (a p) (min t (β p))
    ∃ Y Z W : Time → Path LPPlus → ℝ, Martingale Y pathFiltration glμ[θ,v] ∧
      Martingale Z pathFiltration glμ[θ,v] ∧ Martingale W pathFiltration glμ[θ,v] ∧
      ∀ᵐ p ∂glμ[θ,v], ∀ t,
        Y t p = glFixedContourRootResidual θ id i a b E t p ∧
        Z t p = glFixedContourRootResidual θ id j a b E t p ∧
        W t p = Y t p * Z t p - glFixedContourRootCompensator id i j a b E t p := by
  let e := glContourCollarWidth δ N
  let U := glContourOpenCollar c₁ r₁ e
  let V := glContourOpenCollar c₂ r₂ e
  have he := glContourCollarWidth_pos hδ N
  have hZ (z : ℂ) (hz : z ∈ U ∪ V) : ‖z‖ ≤ (L : ℝ) := by
    rcases hz with hz | hz
    · exact (norm_le_of_mem_glContourOpenCollar hz).trans
        ((add_le_add le_rfl (glContourCollarWidth_le_one δ N)).trans hL₁)
    · exact (norm_le_of_mem_glContourOpenCollar hz).trans
        ((add_le_add le_rfl (glContourCollarWidth_le_one δ N)).trans hL₂)
  refine glFixedContour_zeroStoppedTests_of_boundedWindow θ v i j a β ha hβ haβ T
    (fun p => (hβτ p).trans (glCompactJetStop_le L N T p)) E hE hr₁ hr₂
    (isOpen_glContourOpenCollar c₁ r₁ e) (isOpen_glContourOpenCollar c₂ r₂ e)
    (sphere_subset_glContourOpenCollar he) (sphere_subset_glContourOpenCollar he)
    (δ/2) N L (by positivity) hZ ?_ ?_ hIsolate
  · filter_upwards [hStart, hFloor] with p hp hF he' u hu z hz
    have huτ := hu.2.trans (hβτ p)
    have hJets := glCompactJetStop_stateJets (hZ z hz) (hp he') huτ
    have hD (w : ℂ) (hw : ‖w‖ ≤ (L : ℝ)) :=
      (glCompactJetStop_stateJets hw (hp he') huτ).2.1
    refine ⟨?_, hJets⟩
    rcases hz with hz | hz
    · exact glContourOpenCollar_modulus_ge (p u).val N hδ hL₁
        (fun w hw => hF he' u hu w (Or.inl hw)) hD hz
    · exact glContourOpenCollar_modulus_ge (p u).val N hδ hL₂
        (fun w hw => hF he' u hu w (Or.inr hw)) hD hz
  · exact ae_of_all _ fun p _ u hu z hz w hw =>
      glCompactJetStop_covariationJets (hZ z (Or.inl hz)) (hZ w (Or.inr hw))
        (bot_le.trans_lt hu.1) (hu.2.trans (hβτ p))

end GLNSpde
