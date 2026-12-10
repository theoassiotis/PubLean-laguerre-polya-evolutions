import GLNSpde.Entire.HuaPickrellSPDEJetPrimitive

/-! Joint stopped martingale characteristics of the canonical spectral
value and first derivative, on the original entire-path filtration. -/

noncomputable section

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ComplexConjugate

namespace GLNSpde
open Draft

private theorem hpStoppedSpectralMartingales {s z w : ℂ} {ρ : ℝ}
    {μ : PathLaw (LP (1/2))} {M : HPJetPath → Path Entire}
    (h : isSPDEMartingale Subtype.val μ (hpDrift s) 2 M)
    {τ : HPJetPath → Time} (hτ : IsStoppingTime pathFiltration (fun p => (τ p : WithTop Time)))
    (B : HPStoppedJetBounds s z w ρ τ) :
    (∀ u ∈ hpJetSpectralSet z w ρ,
      Martingale (fun t p => hpStoppedSpectralResidual s τ t p u) pathFiltration μ.toMeasure) ∧
    ∀ u ∈ hpJetSpectralSet z w ρ, ∀ v ∈ hpJetSpectralSet z w ρ,
      Martingale (fun t p => hpStoppedSpectralResidual s τ t p u *
        hpStoppedSpectralResidual s τ t p v - hpStoppedSpectralBracket τ t p u v)
        pathFiltration μ.toMeasure := by
  have hLoc := hpResidual_localMartingales_of_isSPDEMartingale h
  constructor
  · intro u hu
    have hM := martingale_stoppedComplexLocal_of_ae_uniformBound
      (fun t => (measurable_hpResidual_eval s u t).stronglyMeasurable)
      (continuous_hpResidual_path s u) (hLoc.1 u) hτ (B.cap : ℝ)
      (ae_of_all _ fun p t ht => B.residual p t (WithTop.coe_le_coe.mp ht) u hu)
    rw [stoppedProcess_hpJet_coe] at hM
    exact hM
  · intro u hu v hv
    have hBound (p : HPJetPath) (t : Time) (ht : (t : WithTop Time) ≤ (τ p : WithTop Time)) :
        ‖hpCompensatedBracket s u v t p‖ ≤ (B.cap : ℝ)^2 + (B.cap : ℝ) := by
      have ht' := WithTop.coe_le_coe.mp ht
      rw [hpCompensatedBracket_eval]
      apply (norm_sub_le _ _).trans
      have hb := B.bracket p t ht' u hu v hv
      exact add_le_add (by
        rw [norm_mul, pow_two]
        exact mul_le_mul (B.residual p t ht' u hu) (B.residual p t ht' v hv)
          (norm_nonneg _) B.cap.coe_nonneg) hb
    have hM := martingale_stoppedComplexLocal_of_ae_uniformBound
      (fun t => (measurable_hpCompensatedBracket s u v t).stronglyMeasurable)
      (continuous_hpCompensatedBracket_path s u v) (hLoc.2 u v) hτ _ (ae_of_all _ hBound)
    rw [stoppedProcess_hpJet_coe] at hM
    convert hM using 1
    funext t p
    rw [hpCompensatedBracket_eval]
    rfl

set_option maxHeartbeats 900000 in
/-- All value/first-jet complex martingales and pair compensators at the
two chosen sites and their conjugates, with one common stopped time. -/
theorem hpStoppedComplexJetCharacteristics {s z w : ℂ} {ρ : ℝ}
    {μ : PathLaw (LP (1/2))} {M : HPJetPath → Path Entire}
    (h : isSPDEMartingale Subtype.val μ (hpDrift s) 2 M) (hρ : 0 < ρ)
    {τ : HPJetPath → Time} (hτ : IsStoppingTime pathFiltration (fun p => (τ p : WithTop Time)))
    (bounds : HPStoppedJetBounds s z w ρ τ) :
    (∀ d u, u ∈ hpJetCenters z w → Martingale (fun t p => hpStoppedJetResidual s τ d t p u)
      pathFiltration μ.toMeasure) ∧
    ∀ d e u, u ∈ hpJetCenters z w → ∀ v, v ∈ hpJetCenters z w →
      Martingale (fun t p => hpStoppedJetResidual s τ d t p u *
        hpStoppedJetResidual s τ e t p v - hpStoppedJetComplexCompensator τ d e t p u v)
        pathFiltration μ.toMeasure := by
  let P := μ.toMeasure
  let H := hpStoppedSpectralResidual s τ
  let B := hpStoppedSpectralBracket τ
  let S := hpJetSpectralSet z w ρ
  have hSite {u : ℂ} (hu : u ∈ hpJetCenters z w) : u ∈ S :=
    hpJetSpectralSet_contains hu (Metric.mem_closedBall_self hρ.le)
  have hCircle {u : ℂ} (hu : u ∈ hpJetCenters z w) {v : ℂ} (hv : v ∈ Metric.sphere u |ρ|) :
      v ∈ S :=
    hpJetSpectralSet_contains hu (Metric.sphere_subset_closedBall (by
      simpa only [abs_of_pos hρ] using hv))
  have hH := measurable_hpStoppedSpectralResidual s τ hτ
  have hB := measurable_hpStoppedSpectralBracket τ hτ
  have hHD (t : Time) (p : HPJetPath) : Differentiable ℂ (H t p) :=
    (hpResidualPath s p (min t (τ p))).2
  have hBR (t : Time) (p : HPJetPath) (u : ℂ) : Differentiable ℂ (B t p u) :=
    differentiable_hpJetBracketPrimitive_right _ p u
  have hBL (t : Time) (p : HPJetPath) (v : ℂ) : Differentiable ℂ (fun u => B t p u v) :=
    differentiable_hpJetBracketPrimitive_leftJet false _ p v
  have hMix (t : Time) (p : HPJetPath) (v : ℂ) : Differentiable ℂ (fun u => deriv (B t p u) v) :=
    differentiable_hpJetBracketPrimitive_leftJet true _ p v
  have hHB (t : Time) (p : HPJetPath) (u : ℂ) (hu : u ∈ S) : ‖H t p u‖ ≤ (bounds.cap : ℝ) :=
    bounds.residual p _ (min_le_right _ _) u hu
  have hBB (t : Time) (p : HPJetPath) (u v : ℂ) (hu : u ∈ S) (hv : v ∈ S) :
      ‖B t p u v‖ ≤ (bounds.cap : ℝ) :=
    bounds.bracket p _ (min_le_right _ _) u hu v hv
  obtain ⟨hM, hComp⟩ := hpStoppedSpectralMartingales h hτ bounds
  have hHM (u : ℂ) (hu : u ∈ hpJetCenters z w) :
      Martingale (fun t p => H t p u) pathFiltration P := hM u (hSite hu)
  constructor
  · intro d u hu
    cases d
    · exact hHM u hu
    · exact martingale_deriv_at_center_of_bounded (c := u) (H := H) hρ hH
        (fun t p => (hHD t p).differentiableOn)
        (fun t => ⟨_, fun p v hv => hHB t p v (hCircle hu hv)⟩)
        (fun v hv => hM v (hCircle hu hv))
  intro d e u hu v hv
  have hBmL (t : Time) : @Measurable (HPJetPath × ℂ) ℂ ((pathFiltration t).prod inferInstance)
      inferInstance (fun q => B t q.1 q.2 v) := by
    let : MeasurableSpace HPJetPath := pathFiltration t
    have he : Measurable (fun q : HPJetPath × ℂ => (q.1, q.2, v)) :=
      measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
    exact (hB t).comp he
  have hBmR (t : Time) : @Measurable (HPJetPath × ℂ) ℂ ((pathFiltration t).prod inferInstance)
      inferInstance (fun q => B t q.1 u q.2) := by
    let : MeasurableSpace HPJetPath := pathFiltration t
    have he : Measurable (fun q : HPJetPath × ℂ => (q.1, u, q.2)) :=
      measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
    exact (hB t).comp he
  cases d <;> cases e
  · exact hComp u (hSite hu) v (hSite hv)
  · have hh := martingale_deriv_mul_sub_leftDeriv_of_bounded (c := v) (H := H)
      (B := fun t p y => B t p u y) hρ hH hBmR (hHM u hu).stronglyAdapted
      (fun t p => (hHD t p).differentiableOn) (fun t p => (hBR t p u).differentiableOn)
      (fun t => ⟨_, fun p y hy => hHB t p y (hCircle hv hy)⟩)
      (fun t => ⟨_, fun p => hHB t p u (hSite hu)⟩)
      (fun t => ⟨_, fun p y hy => hBB t p u y (hSite hu) (hCircle hv hy)⟩)
      (fun y hy => by simpa only [mul_comm] using hComp u (hSite hu) y (hCircle hv hy))
    change Martingale (fun t p => H t p u * deriv (H t p) v - deriv (B t p u) v) _ _
    simpa only [mul_comm] using hh
  · exact martingale_deriv_mul_sub_leftDeriv_of_bounded (c := u) (H := H)
      (B := fun t p y => B t p y v) hρ hH hBmL (hHM v hv).stronglyAdapted
      (fun t p => (hHD t p).differentiableOn) (fun t p => (hBL t p v).differentiableOn)
      (fun t => ⟨_, fun p y hy => hHB t p y (hCircle hu hy)⟩)
      (fun t => ⟨_, fun p => hHB t p v (hSite hv)⟩)
      (fun t => ⟨_, fun p y hy => hBB t p y v (hCircle hu hy) (hSite hv)⟩)
      (fun y hy => hComp y (hCircle hu hy) v (hSite hv))
  · exact martingale_deriv_mul_sub_mixedDeriv_of_bounded
      (c := u) (d := v) (H := H) (G := H) (B := B) hρ hρ hH hH hB
      (fun t p => (hHD t p).differentiableOn) (fun t p => (hHD t p).differentiableOn)
      (fun t p y _ => (hBR t p y).differentiableOn) (fun t p => (hMix t p v).differentiableOn)
      (fun t => ⟨_, fun p y hy => hHB t p y (hCircle hu hy)⟩)
      (fun t => ⟨_, fun p y hy => hHB t p y (hCircle hv hy)⟩)
      (fun t => ⟨_, fun p y x hy hx => hBB t p y x (hCircle hu hy) (hCircle hv hx)⟩)
      (fun y hy x hx => hComp y (hCircle hu hy) x (hCircle hv hx))

end GLNSpde
