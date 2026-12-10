import GLNSpde.Entire.GLFixedContourSpectralContinuity
import GLNSpde.Entire.ContourParameterLimits

/-! A fixed GL contour can receive pointwise nonreal stopped tests when
the same bounded versions extend throughout a common zero-free collar. -/

noncomputable section

open Complex Filter MeasureTheory Metric Set
open scoped Topology

namespace GLNSpde
open Draft

private theorem stronglyAdapted_fixedSpectralSection {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] (F : Filtration Time mΩ) (H : Time → Ω → E → ℂ)
    (hH : ∀ t, @Measurable (Ω × E) ℂ ((F t).prod inferInstance) inferInstance
      (fun q => H t q.1 q.2)) (z : E) : StronglyAdapted F (fun t ω => H t ω z) := by
  intro t
  let : MeasurableSpace Ω := F t
  exact ((hH t).comp (measurable_id.prodMk measurable_const)).stronglyMeasurable

local notation "glμ[" θ "," v "]" =>
  (positiveCanonicalPathLaw (glBoundaryPathFamily θ v) : Measure (Path LPPlus))

set_option maxHeartbeats 900000 in
/-- On the actual GL entire law, bounded stopped versions of the nonreal
logarithmic tests extend to the whole contours using the zero-free collar.
The optional-sampling tests for the chosen nonreal window are inputs. -/
theorem glFixedContour_zeroStoppedTests_of_nonreal_versions
    (θ : ℝ) (v : UpsilonPlus) (i j : ℕ)
    (a : Path LPPlus → Time) (b : Time → Path LPPlus → Time) (E : Set (Path LPPlus))
    {c₁ c₂ : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    (hSphere₁ : sphere c₁ |r₁| ⊆ U) (hSphere₂ : sphere c₂ |r₂| ⊆ V)
    (H G : Time → Path LPPlus → ℂ → ℂ) (B : Time → Path LPPlus → ℂ → ℂ → ℂ)
    (hH : ∀ t, @Measurable (Path LPPlus × ℂ) ℂ ((pathFiltration t).prod inferInstance) inferInstance
      (fun q => H t q.1 q.2))
    (hG : ∀ t, @Measurable (Path LPPlus × ℂ) ℂ ((pathFiltration t).prod inferInstance) inferInstance
      (fun q => G t q.1 q.2))
    (hB : ∀ t, @Measurable (Path LPPlus × (ℂ × ℂ)) ℂ ((pathFiltration t).prod inferInstance) inferInstance
      (fun q => B t q.1 q.2.1 q.2.2))
    (C₁ C₂ C₃ : Time → ℝ) (hC₁ : ∀ t, 0 ≤ C₁ t) (hC₂ : ∀ t, 0 ≤ C₂ t) (hC₃ : ∀ t, 0 ≤ C₃ t)
    (hBoundH : ∀ t p z, z ∈ U → ‖H t p z‖ ≤ C₁ t)
    (hBoundG : ∀ t p w, w ∈ V → ‖G t p w‖ ≤ C₂ t)
    (hBoundB : ∀ t p z w, z ∈ U → w ∈ V → ‖B t p z w‖ ≤ C₃ t)
    (hMH : ∀ z ∈ U, z.im ≠ 0 → Martingale (fun t p => H t p z) pathFiltration glμ[θ, v])
    (hMG : ∀ w ∈ V, w.im ≠ 0 → Martingale (fun t p => G t p w) pathFiltration glμ[θ, v])
    (hMB : ∀ z ∈ U, ∀ w ∈ V, z.im ≠ 0 → w.im ≠ 0 →
      Martingale (fun t p => H t p z * G t p w - B t p z w) pathFiltration glμ[θ, v])
    (hVersion : ∀ᵐ p ∂glμ[θ, v], ∀ t,
      EqOn (H t p) (glFixedContourLogResidual θ id a b E t p) U ∧
      EqOn (G t p) (glFixedContourLogResidual θ id a b E t p) V ∧
      ∀ z ∈ U, ∀ w ∈ V, B t p z w = glFixedContourLogCompensator id a b E t p z w)
    (hCollar : ∀ᵐ p ∂glμ[θ, v], ∀ t, p ∈ E → a p ≤ b t p ∧
      ∀ q ∈ Icc (a p) (b t p), ∀ z ∈ U ∪ V, (p q).val.val z ≠ 0)
    (hIsolate : ∀ᵐ p ∂glμ[θ, v], ∀ t, p ∈ E → a p ≤ b t p ∧
      ∀ q ∈ Icc (a p) (b t p), strictPositive (positiveCanonicalHomeomorph.symm (p q)).val.1 ∧
        glPositiveDiskIsolatesZero p i q c₁ r₁ ∧ glPositiveDiskIsolatesZero p j q c₂ r₂) :
    ∃ Y Z W : Time → Path LPPlus → ℝ, Martingale Y pathFiltration glμ[θ, v] ∧
      Martingale Z pathFiltration glμ[θ, v] ∧ Martingale W pathFiltration glμ[θ, v] ∧
      ∀ᵐ p ∂glμ[θ, v], ∀ t,
        Y t p = glFixedContourRootResidual θ id i a b E t p ∧
        Z t p = glFixedContourRootResidual θ id j a b E t p ∧
        W t p = Y t p * Z t p - glFixedContourRootCompensator id i j a b E t p := by
  let μ := glμ[θ, v]
  have hCont : ∀ t, ∀ᵐ p ∂μ, ContinuousOn (H t p) U ∧ ContinuousOn (G t p) V ∧
      ContinuousOn (Function.uncurry (B t p)) (U ×ˢ V) := by
    intro t
    filter_upwards [hVersion,hCollar] with p hp hc
    have hL : ContinuousOn (glFixedContourLogResidual θ id a b E t p) U :=
      continuousOn_glFixedContourLogResidual θ id a b E t p (fun hE =>
        ⟨(hc t hE).1, fun q hq z hz => (hc t hE).2 q hq z (Or.inl hz)⟩)
    have hR : ContinuousOn (glFixedContourLogResidual θ id a b E t p) V :=
      continuousOn_glFixedContourLogResidual θ id a b E t p (fun hE =>
        ⟨(hc t hE).1, fun q hq w hw => (hc t hE).2 q hq w (Or.inr hw)⟩)
    have hK := continuousOn_glFixedContourLogCompensator id a b E t p (K := U ×ˢ V) (fun hE =>
      ⟨(hc t hE).1, fun q hq zw hzw => ⟨(hc t hE).2 q hq zw.1 (Or.inl hzw.1),
        (hc t hE).2 q hq zw.2 (Or.inr hzw.2)⟩⟩)
    exact ⟨hL.congr (hp t).1, hR.congr (hp t).2.1,
      hK.congr (fun zw hzw => (hp t).2.2 zw.1 hzw.1 zw.2 hzw.2)⟩
  have hH₁ (z : ℂ) (hz : z ∈ U) : Martingale (fun t p => H t p z) pathFiltration μ :=
    martingale_of_nonreal_on_open_spectralWindow hU (fun z t p => H t p z) hz hMH
      (stronglyAdapted_fixedSpectralSection pathFiltration H hH z)
      (fun t => (hCont t).mono fun _ h => h.1 z hz) C₁ hC₁
      (fun w hw t => ae_of_all _ fun p => hBoundH t p w hw)
  have hG₁ (w : ℂ) (hw : w ∈ V) : Martingale (fun t p => G t p w) pathFiltration μ :=
    martingale_of_nonreal_on_open_spectralWindow hV (fun w t p => G t p w) hw hMG
      (stronglyAdapted_fixedSpectralSection pathFiltration G hG w)
      (fun t => (hCont t).mono fun _ h => h.2.1 w hw) C₂ hC₂
      (fun z hz t => ae_of_all _ fun p => hBoundG t p z hz)
  let Q (zw : ℂ × ℂ) (t : Time) (p : Path LPPlus) := H t p zw.1 * G t p zw.2 - B t p zw.1 zw.2
  have hQA (zw : ℂ × ℂ) : StronglyAdapted pathFiltration (Q zw) := by
    have hB' : StronglyAdapted pathFiltration (fun t p => B t p zw.1 zw.2) :=
      stronglyAdapted_fixedSpectralSection pathFiltration (fun t p (q : ℂ × ℂ) => B t p q.1 q.2) hB zw
    exact ((stronglyAdapted_fixedSpectralSection pathFiltration H hH zw.1).mul
      (stronglyAdapted_fixedSpectralSection pathFiltration G hG zw.2)).sub hB'
  have hQ (zw : ℂ × ℂ) (hzw : zw ∈ U ×ˢ V) : Martingale (Q zw) pathFiltration μ := by
    refine martingale_of_nonrealPairs_on_open_spectralWindow (hU.prod hV) Q hzw
      (fun xy hxy hx hy => hMB xy.1 hxy.1 xy.2 hxy.2 hx hy) (hQA zw) ?_
      (fun t => C₁ t * C₂ t + C₃ t) (fun t => add_nonneg (mul_nonneg (hC₁ t) (hC₂ t)) (hC₃ t)) ?_
    · intro t
      filter_upwards [hCont t] with p h
      have hA₁ : ContinuousOn (fun q : ℂ × ℂ => H t p q.1) (U ×ˢ V) :=
        h.1.comp continuous_fst.continuousOn (fun _ hq => hq.1)
      have hA₂ : ContinuousOn (fun q : ℂ × ℂ => G t p q.2) (U ×ˢ V) :=
        h.2.1.comp continuous_snd.continuousOn (fun _ hq => hq.2)
      exact ((hA₁.mul hA₂).sub h.2.2) zw hzw
    · intro xy hxy t
      exact ae_of_all _ fun p => (norm_sub_le _ _).trans (by
        rw [norm_mul]
        exact add_le_add (mul_le_mul (hBoundH t p xy.1 hxy.1) (hBoundG t p xy.2 hxy.2)
          (norm_nonneg _) (hC₁ t)) (hBoundB t p xy.1 xy.2 hxy.1 hxy.2))
  apply glFixedContour_zeroStoppedTests θ id i j a b E hr₁ hr₂ H G B hH hG hB
    (fun t => ⟨C₁ t, fun p z hz => hBoundH t p z (hSphere₁ hz)⟩)
    (fun t => ⟨C₂ t, fun p w hw => hBoundG t p w (hSphere₂ hw)⟩)
    (fun t => ⟨C₃ t, fun p z w hz hw => hBoundB t p z w (hSphere₁ hz) (hSphere₂ hw)⟩)
    (fun z hz => hH₁ z (hSphere₁ hz)) (fun w hw => hG₁ w (hSphere₂ hw))
    (fun z hz w hw => hQ (z,w) ⟨hSphere₁ hz,hSphere₂ hw⟩) _ hIsolate
  have hS₁ : sphere c₁ r₁ ⊆ U := by rwa [abs_of_nonneg hr₁] at hSphere₁
  have hS₂ : sphere c₂ r₂ ⊆ V := by rwa [abs_of_nonneg hr₂] at hSphere₂
  exact hVersion.mono fun p hp t => ⟨(hp t).1.mono hS₁, (hp t).2.1.mono hS₂,
    fun z hz w hw => (hp t).2.2 z (hS₁ hz) w (hS₂ hw)⟩

end GLNSpde
