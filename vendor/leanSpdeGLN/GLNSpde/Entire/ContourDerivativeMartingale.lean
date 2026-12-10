import GLNSpde.Entire.ContourLocalMartingale
import GLNSpde.Stochastic.BoundedLocalMartingale
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Cauchy's formula transports the bounded stopped martingale property
and the compensator through the spectral derivatives in (68). -/

noncomputable section

open Set MeasureTheory
open scoped NNReal

namespace GLNSpde
open Draft
open MatrixBougerol.CharacteristicIncrementLaw (martingale_continuousLinearMap)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {F : Filtration Time mΩ}

private def cauchyConstant : ℂ := 2 * (Real.pi : ℂ) * Complex.I

private theorem cauchyConstant_ne_zero : cauchyConstant ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

private def cauchyDerivativeWeight (c : ℂ) (z : ℂ) : ℂ := 1 / (z - c)^2

private theorem measurable_cauchyDerivativeWeight (c : ℂ) :
    Measurable (cauchyDerivativeWeight c) := by
  unfold cauchyDerivativeWeight
  fun_prop

private theorem norm_cauchyDerivativeWeight {c : ℂ} {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : z ∈ Metric.sphere c |r|) : ‖cauchyDerivativeWeight c z‖ = 1 / r^2 := by
  rw [cauchyDerivativeWeight, norm_div, norm_one, norm_pow, ← dist_eq_norm,
    Metric.mem_sphere.mp hz, abs_of_pos hr]

private theorem circleIntegral_cauchyDerivativeWeight {h : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hD : DifferentiableOn ℂ h (Metric.closedBall c r)) :
    circleIntegral (fun z => cauchyDerivativeWeight c z * h z) c r =
      cauchyConstant * deriv h c :=
  DifferentiableOn.deriv_eq_smul_circleIntegral hr hD

private theorem measurable_weightedPast {c : ℂ} {H : Time → Ω → ℂ → ℂ}
    (hH : ∀ t, @Measurable (Ω × ℂ) ℂ ((F t).prod inferInstance) inferInstance
      (fun q => H t q.1 q.2)) (t : Time) :
    @Measurable (Ω × ℂ) ℂ ((F t).prod inferInstance) inferInstance
      (fun q => cauchyDerivativeWeight c q.2 * H t q.1 q.2) := by
  let : MeasurableSpace Ω := F t
  exact ((measurable_cauchyDerivativeWeight c).comp measurable_snd).mul (hH t)

private theorem bounded_weightedCircle {c : ℂ} {r : ℝ} (hr : 0 < r) {H : Time → Ω → ℂ → ℂ}
    (hH : ∀ t, ∃ C : ℝ, ∀ ω z, z ∈ Metric.sphere c |r| → ‖H t ω z‖ ≤ C) (t : Time) :
    ∃ C : ℝ, ∀ ω z, z ∈ Metric.sphere c |r| →
      ‖cauchyDerivativeWeight c z * H t ω z‖ ≤ C := by
  obtain ⟨C, hC⟩ := hH t
  refine ⟨(1 / r^2) * C, fun ω z hz => ?_⟩
  rw [norm_mul, norm_cauchyDerivativeWeight hr hz]
  exact mul_le_mul_of_nonneg_left (hC ω z hz) (by positivity)

/-- The spectral derivative at the center of a deterministic disc of
a bounded stopped holomorphic martingale field is again a martingale. -/
theorem martingale_deriv_at_center_of_bounded
    {c : ℂ} {r : ℝ} (hr : 0 < r) {H : Time → Ω → ℂ → ℂ}
    (hH : ∀ t, @Measurable (Ω × ℂ) ℂ ((F t).prod inferInstance) inferInstance
      (fun q => H t q.1 q.2))
    (hD : ∀ t ω, DifferentiableOn ℂ (H t ω) (Metric.closedBall c r))
    (hB : ∀ t, ∃ C : ℝ, ∀ ω z, z ∈ Metric.sphere c |r| → ‖H t ω z‖ ≤ C)
    (hM : ∀ z, z ∈ Metric.sphere c |r| → Martingale (fun t ω => H t ω z) F P) :
    Martingale (fun t ω => deriv (H t ω) c) F P := by
  have hArc := martingale_circleIntegral_of_bounded (c := c) (r := r)
    (H := fun t ω z => cauchyDerivativeWeight c z * H t ω z)
    (measurable_weightedPast hH) (bounded_weightedCircle hr hB)
    (fun z hz => martingale_continuousLinearMap F _ (hM z hz)
      (ContinuousLinearMap.mul ℝ ℂ (cauchyDerivativeWeight c z)))
  let L : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ cauchyConstant⁻¹
  have hScaled := martingale_continuousLinearMap F _ hArc L
  have he : (fun t ω => L (circleIntegral
      (fun z => cauchyDerivativeWeight c z * H t ω z) c r)) =
      fun t ω => deriv (H t ω) c := by
    funext t ω
    change cauchyConstant⁻¹ * circleIntegral
      (fun z => cauchyDerivativeWeight c z * H t ω z) c r = _
    rw [circleIntegral_cauchyDerivativeWeight hr (hD t ω), ← mul_assoc,
      inv_mul_cancel₀ cauchyConstant_ne_zero, one_mul]
  rw [← he]
  exact hScaled

/-- The product of the two spectral derivatives, compensated by the
cross derivative of the same bracket field, is a martingale.
The bracket regularity is needed only on the stated deterministic discs. -/
theorem martingale_deriv_mul_sub_mixedDeriv_of_bounded
    {c d : ℂ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    {H G : Time → Ω → ℂ → ℂ} {B : Time → Ω → ℂ → ℂ → ℂ}
    (hH : ∀ t, @Measurable (Ω × ℂ) ℂ ((F t).prod inferInstance) inferInstance
      (fun q => H t q.1 q.2))
    (hG : ∀ t, @Measurable (Ω × ℂ) ℂ ((F t).prod inferInstance) inferInstance
      (fun q => G t q.1 q.2))
    (hB : ∀ t, @Measurable (Ω × (ℂ × ℂ)) ℂ ((F t).prod inferInstance) inferInstance
      (fun q => B t q.1 q.2.1 q.2.2))
    (hHD : ∀ t ω, DifferentiableOn ℂ (H t ω) (Metric.closedBall c r))
    (hGD : ∀ t ω, DifferentiableOn ℂ (G t ω) (Metric.closedBall d s))
    (hBR : ∀ t ω z, z ∈ Metric.closedBall c r →
      DifferentiableOn ℂ (B t ω z) (Metric.closedBall d s))
    (hBL : ∀ t ω, DifferentiableOn ℂ (fun z => deriv (B t ω z) d) (Metric.closedBall c r))
    (hHB : ∀ t, ∃ C : ℝ, ∀ ω z, z ∈ Metric.sphere c |r| → ‖H t ω z‖ ≤ C)
    (hGB : ∀ t, ∃ C : ℝ, ∀ ω w, w ∈ Metric.sphere d |s| → ‖G t ω w‖ ≤ C)
    (hBB : ∀ t, ∃ C : ℝ, ∀ ω z w, z ∈ Metric.sphere c |r| → w ∈ Metric.sphere d |s| →
      ‖B t ω z w‖ ≤ C)
    (hM : ∀ z, z ∈ Metric.sphere c |r| → ∀ w, w ∈ Metric.sphere d |s| →
      Martingale (fun t ω => H t ω z * G t ω w - B t ω z w) F P) :
    Martingale (fun t ω => deriv (H t ω) c * deriv (G t ω) d -
      deriv (fun z => deriv (B t ω z) d) c) F P := by
  let H' (t : Time) (ω : Ω) (z : ℂ) := cauchyDerivativeWeight c z * H t ω z
  let G' (t : Time) (ω : Ω) (w : ℂ) := cauchyDerivativeWeight d w * G t ω w
  let B' (t : Time) (ω : Ω) (z w : ℂ) :=
    (cauchyDerivativeWeight c z * cauchyDerivativeWeight d w) * B t ω z w
  have hBJ (t : Time) : @Measurable (Ω × (ℂ × ℂ)) ℂ ((F t).prod inferInstance) inferInstance
      (fun q => B' t q.1 q.2.1 q.2.2) := by
    let : MeasurableSpace Ω := F t
    exact (((measurable_cauchyDerivativeWeight c).comp (measurable_fst.comp measurable_snd)).mul
      ((measurable_cauchyDerivativeWeight d).comp (measurable_snd.comp measurable_snd))).mul (hB t)
  have hBB' (t : Time) : ∃ C : ℝ, ∀ ω z w,
      z ∈ Metric.sphere c |r| → w ∈ Metric.sphere d |s| → ‖B' t ω z w‖ ≤ C := by
    obtain ⟨C, hC⟩ := hBB t
    refine ⟨((1 / r^2) * (1 / s^2)) * C, fun ω z w hz hw => ?_⟩
    simp only [B', norm_mul, norm_cauchyDerivativeWeight hr hz, norm_cauchyDerivativeWeight hs hw]
    exact mul_le_mul_of_nonneg_left (hC ω z w hz hw) (by positivity)
  have hM' (z : ℂ) (hz : z ∈ Metric.sphere c |r|) (w : ℂ) (hw : w ∈ Metric.sphere d |s|) :
      Martingale (fun t ω => H' t ω z * G' t ω w - B' t ω z w) F P := by
    have he : (fun t ω => H' t ω z * G' t ω w - B' t ω z w) =
        fun t ω => (cauchyDerivativeWeight c z * cauchyDerivativeWeight d w) *
          (H t ω z * G t ω w - B t ω z w) := by
      funext t ω
      dsimp [H', G', B']
      ring
    rw [he]
    exact martingale_continuousLinearMap F _ (hM z hz w hw)
      (ContinuousLinearMap.mul ℝ ℂ (cauchyDerivativeWeight c z * cauchyDerivativeWeight d w))
  have hArc := martingale_circleIntegral_mul_sub_doubleCircleIntegral_of_bounded
    (c := c) (d := d) (r := r) (s := s) (H := H') (G := G') (B := B')
    (measurable_weightedPast hH) (measurable_weightedPast hG) hBJ
    (bounded_weightedCircle hr hHB) (bounded_weightedCircle hs hGB) hBB' hM'
  have hBA (t : Time) (ω : Ω) :
      circleIntegral (fun z => circleIntegral (B' t ω z) d s) c r =
        cauchyConstant^2 * deriv (fun z => deriv (B t ω z) d) c := by
    let Q (z : ℂ) := deriv (B t ω z) d
    have hEq : EqOn (fun z => circleIntegral (B' t ω z) d s)
        (fun z => cauchyDerivativeWeight c z * (cauchyConstant * Q z))
        (Metric.sphere c r) := by
      intro z hz
      change circleIntegral (fun w => (cauchyDerivativeWeight c z * cauchyDerivativeWeight d w) *
        B t ω z w) d s = _
      simp_rw [mul_assoc]
      rw [circleIntegral.integral_const_mul,
        circleIntegral_cauchyDerivativeWeight hs
          (hBR t ω z (Metric.sphere_subset_closedBall hz))]
    rw [circleIntegral.integral_congr hr.le hEq]
    calc
      _ = cauchyConstant * circleIntegral (fun z => cauchyDerivativeWeight c z * Q z) c r := by
        rw [← circleIntegral.integral_const_mul]
        congr 1
        funext z
        ring
      _ = _ := by
        rw [circleIntegral_cauchyDerivativeWeight hr (hBL t ω), pow_two, mul_assoc]
  let L : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (cauchyConstant^2)⁻¹
  have hScaled := martingale_continuousLinearMap F _ hArc L
  have he : (fun t ω => L (circleIntegral (H' t ω) c r * circleIntegral (G' t ω) d s -
      circleIntegral (fun z => circleIntegral (B' t ω z) d s) c r)) =
      fun t ω => deriv (H t ω) c * deriv (G t ω) d -
        deriv (fun z => deriv (B t ω z) d) c := by
    funext t ω
    change (cauchyConstant^2)⁻¹ * (circleIntegral (H' t ω) c r *
      circleIntegral (G' t ω) d s - _) = _
    have hHA : circleIntegral (H' t ω) c r = cauchyConstant * deriv (H t ω) c :=
      circleIntegral_cauchyDerivativeWeight hr (hHD t ω)
    have hGA : circleIntegral (G' t ω) d s = cauchyConstant * deriv (G t ω) d :=
      circleIntegral_cauchyDerivativeWeight hs (hGD t ω)
    rw [hHA, hGA, hBA]
    field_simp [cauchyConstant_ne_zero]
  rw [← he]
  exact hScaled

/-- A single stopping time on which a continuous adapted complex local
martingale is bounded gives a true martingale in the same filtration. -/
theorem martingale_stoppedComplexLocal_of_ae_uniformBound {Ω₀ : Type}
    {m : MeasurableSpace Ω₀} {Q : Measure Ω₀} [IsProbabilityMeasure Q]
    {ℱ : Filtration Time m} {X : Process Ω₀ ℂ}
    (hA : StronglyAdapted ℱ X) (hC : ∀ ω, Continuous (fun t => X t ω))
    (hM : isComplexLocalMartingale Q ℱ X) {τ : Ω₀ → WithTop Time}
    (hτ : IsStoppingTime ℱ τ) (b : ℝ)
    (hB : ∀ᵐ ω ∂Q, ∀ t : Time, (t : WithTop Time) ≤ τ ω → ‖X t ω‖ ≤ b) :
    Martingale (stoppedProcess X τ) ℱ Q := by
  apply martingale_complex_of_re_im
  · exact martingale_stoppedLocal_of_ae_uniformBound
      (fun t => Complex.continuous_re.comp_stronglyMeasurable (hA t))
      (fun ω => Complex.continuous_re.comp (hC ω)) hM.1 hτ b
      (hB.mono fun ω hw t ht => by
        rw [Real.norm_eq_abs]
        exact (Complex.abs_re_le_norm _).trans (hw t ht))
  · exact martingale_stoppedLocal_of_ae_uniformBound
      (fun t => Complex.continuous_im.comp_stronglyMeasurable (hA t))
      (fun ω => Complex.continuous_im.comp (hC ω)) hM.2 hτ b
      (hB.mono fun ω hw t ht => by
        rw [Real.norm_eq_abs]
        exact (Complex.abs_im_le_norm _).trans (hw t ht))

end GLNSpde
