import GLNSpde.Entire.ContourLocalMartingale

/-! The model-independent stochastic packing step for the one or two
weighted contours used to extract an evolving zero. -/

noncomputable section

open Complex Filter MeasureTheory Metric Set
open MatrixBougerol.CharacteristicIncrementLaw (martingale_continuousLinearMap)

namespace GLNSpde
open Draft

private theorem norm_le_of_contour_sphere {c z : ℂ} {r : ℝ} (hz : z ∈ sphere c |r|) :
    ‖z‖ ≤ ‖c‖ + |r| := by
  calc
    ‖z‖ = ‖(z - c) + c‖ := by rw [sub_add_cancel]
    _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
    _ = ‖c‖ + |r| := by rw [← dist_eq_norm, mem_sphere.mp hz, add_comm]

section Martingales

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {F : Filtration Time mΩ}

private theorem weightedJoint {H : Time → Ω → ℂ → ℂ}
    (hH : ∀ t, @Measurable (Ω × ℂ) ℂ ((F t).prod inferInstance) inferInstance
      (fun q => H t q.1 q.2)) (t : Time) :
    @Measurable (Ω × ℂ) ℂ ((F t).prod inferInstance) inferInstance
      (fun q => q.2 * H t q.1 q.2) := by
  let : MeasurableSpace Ω := F t
  exact measurable_snd.mul (hH t)

private theorem weightedBound {H : Time → Ω → ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hH : ∀ t, ∃ C : ℝ, ∀ ω z, z ∈ sphere c |r| → ‖H t ω z‖ ≤ C) :
    ∀ t, ∃ C : ℝ, ∀ ω z, z ∈ sphere c |r| → ‖z * H t ω z‖ ≤ C := by
  intro t
  obtain ⟨C, hC⟩ := hH t
  refine ⟨(‖c‖ + |r|) * max C 0, fun ω z hz => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (norm_le_of_contour_sphere hz) ((hC ω z hz).trans (le_max_left _ _))
    (norm_nonneg _) (by positivity)

set_option maxHeartbeats 800000 in
/-- Bounded pointwise logarithmic tests give real normalized zero
martingales and compensated products once the deterministic weighted
integrals are known to be the indicated real quantities. -/
theorem exists_real_weightedContourMartingales (N : ℂ) {c₁ c₂ : ℂ} {r₁ r₂ : ℝ}
    (H G : Time → Ω → ℂ → ℂ) (B : Time → Ω → ℂ → ℂ → ℂ)
    (hH : ∀ t, @Measurable (Ω × ℂ) ℂ ((F t).prod inferInstance) inferInstance
      (fun q => H t q.1 q.2))
    (hG : ∀ t, @Measurable (Ω × ℂ) ℂ ((F t).prod inferInstance) inferInstance
      (fun q => G t q.1 q.2))
    (hB : ∀ t, @Measurable (Ω × (ℂ × ℂ)) ℂ ((F t).prod inferInstance) inferInstance
      (fun q => B t q.1 q.2.1 q.2.2))
    (hBoundH : ∀ t, ∃ C : ℝ, ∀ ω z, z ∈ sphere c₁ |r₁| → ‖H t ω z‖ ≤ C)
    (hBoundG : ∀ t, ∃ C : ℝ, ∀ ω w, w ∈ sphere c₂ |r₂| → ‖G t ω w‖ ≤ C)
    (hBoundB : ∀ t, ∃ C : ℝ, ∀ ω z w, z ∈ sphere c₁ |r₁| → w ∈ sphere c₂ |r₂| →
      ‖B t ω z w‖ ≤ C)
    (hMH : ∀ z ∈ sphere c₁ |r₁|, Martingale (fun t ω => H t ω z) F P)
    (hMG : ∀ w ∈ sphere c₂ |r₂|, Martingale (fun t ω => G t ω w) F P)
    (hMB : ∀ z ∈ sphere c₁ |r₁|, ∀ w ∈ sphere c₂ |r₂|,
      Martingale (fun t ω => H t ω z * G t ω w - B t ω z w) F P)
    (Y Z A : Time → Ω → ℝ)
    (hAgree : ∀ᵐ ω ∂P, ∀ t,
      N * (∮ z in C(c₁,r₁), z * H t ω z) = (Y t ω : ℂ) ∧
      N * (∮ w in C(c₂,r₂), w * G t ω w) = (Z t ω : ℂ) ∧
      N^2 * (∮ z in C(c₁,r₁), ∮ w in C(c₂,r₂), z * w * B t ω z w) = (A t ω : ℂ)) :
    ∃ U V W : Time → Ω → ℝ, Martingale U F P ∧ Martingale V F P ∧ Martingale W F P ∧
      ∀ᵐ ω ∂P, ∀ t, U t ω = Y t ω ∧ V t ω = Z t ω ∧ W t ω = U t ω * V t ω - A t ω := by
  let H₁ (t : Time) (ω : Ω) (z : ℂ) := z * H t ω z
  let G₁ (t : Time) (ω : Ω) (w : ℂ) := w * G t ω w
  let B₁ (t : Time) (ω : Ω) (z w : ℂ) := z * w * B t ω z w
  have hJointB (t : Time) : @Measurable (Ω × (ℂ × ℂ)) ℂ ((F t).prod inferInstance) inferInstance
      (fun q => B₁ t q.1 q.2.1 q.2.2) := by
    let : MeasurableSpace Ω := F t
    exact (((measurable_fst.comp measurable_snd).mul
      (measurable_snd.comp measurable_snd)).mul (hB t))
  have hBoundB₁ (t : Time) : ∃ C : ℝ, ∀ ω z w,
      z ∈ sphere c₁ |r₁| → w ∈ sphere c₂ |r₂| → ‖B₁ t ω z w‖ ≤ C := by
    obtain ⟨C, hC⟩ := hBoundB t
    refine ⟨((‖c₁‖ + |r₁|) * (‖c₂‖ + |r₂|)) * max C 0, fun ω z w hz hw => ?_⟩
    simp only [B₁, norm_mul]
    exact mul_le_mul (mul_le_mul (norm_le_of_contour_sphere hz) (norm_le_of_contour_sphere hw)
      (norm_nonneg _) (by positivity)) ((hC ω z w hz hw).trans (le_max_left _ _))
      (norm_nonneg _) (by positivity)
  let K (z : ℂ) : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ z
  have hH₁ (z : ℂ) (hz : z ∈ sphere c₁ |r₁|) :
      Martingale (fun t ω => H₁ t ω z) F P :=
    martingale_continuousLinearMap F _ (hMH z hz) (K z)
  have hG₁ (w : ℂ) (hw : w ∈ sphere c₂ |r₂|) :
      Martingale (fun t ω => G₁ t ω w) F P :=
    martingale_continuousLinearMap F _ (hMG w hw) (K w)
  have hB₁ (z : ℂ) (hz : z ∈ sphere c₁ |r₁|) (w : ℂ) (hw : w ∈ sphere c₂ |r₂|) :
      Martingale (fun t ω => H₁ t ω z * G₁ t ω w - B₁ t ω z w) F P := by
    have he : (fun t ω => H₁ t ω z * G₁ t ω w - B₁ t ω z w) =
        fun t ω => K (z*w) (H t ω z * G t ω w - B t ω z w) := by
      funext t ω
      change (z * H t ω z) * (w * G t ω w) - z * w * B t ω z w =
        z * w * (H t ω z * G t ω w - B t ω z w)
      ring
    rw [he]
    exact martingale_continuousLinearMap F _ (hMB z hz w hw) (K (z*w))
  let U₀ (t : Time) (ω : Ω) := circleIntegral (H₁ t ω) c₁ r₁
  let V₀ (t : Time) (ω : Ω) := circleIntegral (G₁ t ω) c₂ r₂
  let C₀ (t : Time) (ω : Ω) := circleIntegral (fun z => circleIntegral (B₁ t ω z) c₂ r₂) c₁ r₁
  have hU₀ : Martingale U₀ F P :=
    martingale_circleIntegral_of_bounded (weightedJoint hH)
      (weightedBound hBoundH) hH₁
  have hV₀ : Martingale V₀ F P :=
    martingale_circleIntegral_of_bounded (weightedJoint hG)
      (weightedBound hBoundG) hG₁
  have hW₀ : Martingale (fun t ω => U₀ t ω * V₀ t ω - C₀ t ω) F P :=
    martingale_circleIntegral_mul_sub_doubleCircleIntegral_of_bounded
      (weightedJoint hH) (weightedJoint hG) hJointB
      (weightedBound hBoundH) (weightedBound hBoundG) hBoundB₁ hB₁
  let R (z : ℂ) : ℂ →L[ℝ] ℝ := Complex.reCLM.comp (K z)
  let U (t : Time) (ω : Ω) := (N * U₀ t ω).re
  let V (t : Time) (ω : Ω) := (N * V₀ t ω).re
  let W (t : Time) (ω : Ω) := (N^2 * (U₀ t ω * V₀ t ω - C₀ t ω)).re
  refine ⟨U, V, W, martingale_continuousLinearMap F _ hU₀ (R N),
    martingale_continuousLinearMap F _ hV₀ (R N),
    martingale_continuousLinearMap F _ hW₀ (R (N^2)), ?_⟩
  filter_upwards [hAgree] with ω h t
  obtain ⟨hU,hV,hC⟩ := h t
  change N * U₀ t ω = (Y t ω : ℂ) at hU
  change N * V₀ t ω = (Z t ω : ℂ) at hV
  change N^2 * C₀ t ω = (A t ω : ℂ) at hC
  have hu : U t ω = Y t ω := by
    change (N * U₀ t ω).re = _
    rw [hU, Complex.ofReal_re]
  have hv : V t ω = Z t ω := by
    change (N * V₀ t ω).re = _
    rw [hV, Complex.ofReal_re]
  refine ⟨hu,hv,?_⟩
  change (N^2 * (U₀ t ω * V₀ t ω - C₀ t ω)).re = U t ω * V t ω - A t ω
  rw [show N^2 * (U₀ t ω * V₀ t ω - C₀ t ω) =
      (N * U₀ t ω) * (N * V₀ t ω) - N^2 * C₀ t ω by ring,
    hU, hV, hC, hu, hv, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re]

end Martingales
end GLNSpde
