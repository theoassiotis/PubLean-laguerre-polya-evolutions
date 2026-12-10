import GLNSpde.Entire.GLFixedContourFromNonreal
import GLNSpde.Entire.GLFixedContourWindowFields

/-! The exact real GL zero tests on selected contour windows. The
deterministic collars furnish the jointly measurable bounded versions
used to extend the centered pointwise nonreal martingales. -/

noncomputable section

open Complex Filter MeasureTheory Metric ProbabilityTheory Set
open scoped NNReal Topology

namespace GLNSpde
open Draft

local notation "glμ[" θ "," v "]" =>
  (positiveCanonicalPathLaw (glBoundaryPathFamily θ v) : Measure (Path LPPlus))

private theorem stronglyAdapted_glContourWindowSection {Z : Type} [MeasurableSpace Z]
    (H : Time → Path LPPlus → Z → ℂ)
    (hH : ∀ t, @Measurable (Path LPPlus × Z) ℂ ((pathFiltration t).prod inferInstance) inferInstance
      (fun q => H t q.1 q.2)) (z : Z) :
    StronglyAdapted pathFiltration (fun t p => H t p z) := by
  intro t
  let : MeasurableSpace (Path LPPlus) := pathFiltration t
  exact ((hH t).comp (measurable_id.prodMk measurable_const)).stronglyMeasurable

set_option maxHeartbeats 1000000 in
/-- Receive centered nonreal tests on an ordered stopped time window.
The deterministic zero-free chart supplies the bounded literal versions
and transfers the tests to the real points of the contour and its diagonal. -/
theorem glFixedContour_zeroStoppedTests_of_window_nonreal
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
    let L (z : ℂ) (t : Time) (p : Path LPPlus) := glFixedContourLogResidual θ id a b E t p z
    let K (z w : ℂ) (t : Time) (p : Path LPPlus) := glFixedContourLogCompensator id a b E t p z w
    (∀ z ∈ U ∪ V, z.im ≠ 0 → ∀ C : ℝ, 0 ≤ C →
      (∀ᵐ p ∂glμ[θ,v], ∀ t, ‖L z t p‖ ≤ C) →
      Martingale (L z) pathFiltration glμ[θ,v]) →
    (∀ z ∈ U, ∀ w ∈ V, z.im ≠ 0 → w.im ≠ 0 →
      ∀ C D : ℝ, 0 ≤ C → 0 ≤ D →
      (∀ᵐ p ∂glμ[θ,v], ∀ t, ‖L z t p‖ ≤ C ∧ ‖L w t p‖ ≤ C ∧ ‖K z w t p‖ ≤ D) →
      Martingale (fun t p => L z t p * L w t p - K z w t p) pathFiltration glμ[θ,v]) →
    ∃ Y Z W : Time → Path LPPlus → ℝ, Martingale Y pathFiltration glμ[θ,v] ∧
      Martingale Z pathFiltration glμ[θ,v] ∧ Martingale W pathFiltration glμ[θ,v] ∧
      ∀ᵐ p ∂glμ[θ,v], ∀ t,
        Y t p = glFixedContourRootResidual θ id i a b E t p ∧
        Z t p = glFixedContourRootResidual θ id j a b E t p ∧
        W t p = Y t p * Z t p - glFixedContourRootCompensator id i j a b E t p := by
  intro b L K hL hK
  have hE' (t : Time) : MeasurableSet[pathFiltration t] (E ∩ {p | a p ≤ t}) := by
    simpa only [WithTop.coe_le_coe] using ((ha.measurableSet E).mp hE).2 t
  obtain ⟨H,B,C,D,hHm,hBm,hC,hD,hHb,hBb,hVer⟩ :=
    exists_glFixedContour_boundedWindowVersions θ glμ[θ,v] a β ha hβ haβ T hβT
      E hE' U V δ R Z hδ hZ hChart hCov
  have hHadapt (z : ℂ) := stronglyAdapted_glContourWindowSection H hHm z
  have hBadapt (z w : ℂ) := stronglyAdapted_glContourWindowSection
    (fun t p (q : ℂ × ℂ) => B t p q.1 q.2) hBm (z,w)
  have hMH (z : ℂ) (hz : z ∈ U ∪ V) (hz' : z.im ≠ 0) :
      Martingale (fun t p => H t p z) pathFiltration glμ[θ,v] := by
    have hm := hL z hz hz' C hC (hVer.mono fun p hp t => by
      have he : H t p z = L z t p := (hp t).1 hz
      rw [← he]
      exact hHb t p z)
    exact hm.congr (hHadapt z) (fun t => hVer.mono fun p hp => ((hp t).1 hz).symm)
  have hMB (z : ℂ) (hz : z ∈ U) (w : ℂ) (hw : w ∈ V) (hz' : z.im ≠ 0) (hw' : w.im ≠ 0) :
      Martingale (fun t p => H t p z * H t p w - B t p z w) pathFiltration glμ[θ,v] := by
    have hm := hK z hz w hw hz' hw' C D hC hD (hVer.mono fun p hp t => by
      have hzEq : H t p z = L z t p := (hp t).1 (Or.inl hz)
      have hwEq : H t p w = L w t p := (hp t).1 (Or.inr hw)
      have hKEq : B t p z w = K z w t p := (hp t).2 z hz w hw
      rw [← hzEq, ← hwEq, ← hKEq]
      exact ⟨hHb t p z,hHb t p w,hBb t p z w⟩)
    apply hm.congr (((hHadapt z).mul (hHadapt w)).sub (hBadapt z w))
    intro t
    filter_upwards [hVer] with p hp
    change L z t p * L w t p - K z w t p = H t p z * H t p w - B t p z w
    have hzEq : H t p z = L z t p := (hp t).1 (Or.inl hz)
    have hwEq : H t p w = L w t p := (hp t).1 (Or.inr hw)
    have hKEq : B t p z w = K z w t p := (hp t).2 z hz w hw
    rw [hzEq, hwEq, hKEq]
  have hab (p : Path LPPlus) (t : Time) : a p ≤ b t p := le_max_left _ _
  have hbβ (p : Path LPPlus) (t : Time) : b t p ≤ β p := max_le (haβ p) (min_le_right _ _)
  apply glFixedContour_zeroStoppedTests_of_nonreal_versions θ v i j a b E hr₁ hr₂ hU hV hSphere₁ hSphere₂
    H H B hHm hHm hBm (fun _ => C) (fun _ => C) (fun _ => D) (fun _ => hC) (fun _ => hC) (fun _ => hD)
    (fun t p z _ => hHb t p z) (fun t p w _ => hHb t p w) (fun t p z w _ _ => hBb t p z w)
    (fun z hz => hMH z (Or.inl hz)) (fun w hw => hMH w (Or.inr hw)) hMB
  · exact hVer.mono fun p hp t => ⟨(hp t).1.mono subset_union_left, (hp t).1.mono subset_union_right, (hp t).2⟩
  · exact hChart.mono fun p hp t he => ⟨hab p t, fun q hq z hz =>
      norm_pos_iff.mp (hδ.trans_le (hp he q ⟨hq.1,hq.2.trans (hbβ p t)⟩ z hz).1)⟩
  · exact hIsolate.mono fun p hp t he => ⟨hab p t, fun q hq =>
      hp he q ⟨hq.1,hq.2.trans (hbβ p t)⟩⟩

end GLNSpde
