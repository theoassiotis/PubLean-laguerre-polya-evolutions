import GLNSpde.Draft.Processes
import ISDE.Finite.ContinuousClosedExitMartingale
import MatrixBougerol.CharacteristicIncrementLaw
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-! Deterministic parameter integration of bounded stopped martingales.
The same boundedness and joint past-measurability permit integration on
one circle and on two circles in the compensated product identity. -/

noncomputable section

open Filter Set MeasureTheory
open scoped NNReal

namespace GLNSpde
open Draft
open MatrixBougerol.CharacteristicIncrementLaw (martingale_continuousLinearMap)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {F : Filtration Time mΩ}

private theorem measurable_ambient_prod_of_measurable_past
    {A E : Type*} [MeasurableSpace A] [MeasurableSpace E] {t : Time} {h : Ω × A → E}
    (hh : @Measurable (Ω × A) E ((F t).prod inferInstance) inferInstance h) :
    Measurable h := by
  have hω : @Measurable Ω Ω mΩ (F t) id := measurable_id.mono (F.le t) le_rfl
  exact hh.comp ((hω.comp measurable_fst).prodMk measurable_snd)

private theorem integrable_of_measurable_of_bounded
    {A E : Type*} [MeasurableSpace A] {ν : Measure A} [IsFiniteMeasure ν]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {h : A → E} (hh : Measurable h) {C : ℝ} (hC : ∀ a, ‖h a‖ ≤ C) : Integrable h ν :=
  (integrable_const C).mono' hh.aestronglyMeasurable (Eventually.of_forall hC)

/-- A bounded, jointly past-measurable family of martingales can be
integrated against any finite deterministic measure. The bound may depend
on the observation time. -/
theorem martingale_integral_parameter_of_bounded
    {A E : Type*} [MeasurableSpace A] (ν : Measure A) [IsFiniteMeasure ν]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {H : Time → Ω → A → E}
    (hJoint : ∀ t, @Measurable (Ω × A) E ((F t).prod inferInstance) inferInstance
      (fun q => H t q.1 q.2))
    (hBound : ∀ t, ∃ C : ℝ, ∀ ω a, ‖H t ω a‖ ≤ C)
    (hM : ∀ᵐ a ∂ν, Martingale (fun t ω => H t ω a) F P) :
    Martingale (fun t ω => ∫ a, H t ω a ∂ν) F P := by
  have hJointI (t : Time) (Q : Measure Ω) [IsFiniteMeasure Q] :
      Integrable (fun q : Ω × A => H t q.1 q.2) (Q.prod ν) := by
    obtain ⟨C, hC⟩ := hBound t
    exact integrable_of_measurable_of_bounded
      (measurable_ambient_prod_of_measurable_past (F := F) (hJoint t)) (fun q => hC q.1 q.2)
  refine ISDE.Finite.martingale_of_setIntegral_eq F _ ?_
    (fun t => (hJointI t P).integral_prod_left) ?_
  · intro t
    let : MeasurableSpace Ω := F t
    exact (hJoint t).stronglyMeasurable.integral_prod_right'
  · intro s t hst B hB
    have hSwap (u : Time) :
        (∫ ω in B, ∫ a, H u ω a ∂ν ∂P) = ∫ a, ∫ ω in B, H u ω a ∂P ∂ν :=
      integral_integral_swap (hJointI u (P.restrict B))
    rw [hSwap t, hSwap s]
    apply integral_congr_ae
    filter_upwards [hM] with a ha
    exact (ha.setIntegral_eq hst hB).symm

omit [IsProbabilityMeasure P] in
/-- Real and imaginary martingales in one filtration give a complex
martingale, in the real Banach-space convention used by Mathlib. -/
theorem martingale_complex_of_re_im {M : Time → Ω → ℂ}
    (hRe : Martingale (fun t ω => (M t ω).re) F P)
    (hIm : Martingale (fun t ω => (M t ω).im) F P) :
    Martingale M F P := by
  let L : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ Complex.I).comp Complex.ofRealCLM
  have hR := martingale_continuousLinearMap F _ hRe Complex.ofRealCLM
  have hI := martingale_continuousLinearMap F _ hIm L
  have hEq : M = fun t ω => (Complex.ofRealCLM ((M t ω).re)) + L ((M t ω).im) := by
    funext t ω
    change M t ω = ((M t ω).re : ℂ) + Complex.I * ((M t ω).im : ℂ)
    simpa only [mul_comm Complex.I] using (Complex.re_add_im (M t ω)).symm
  rw [hEq]
  exact hR.add hI

omit [IsProbabilityMeasure P] in
private theorem martingale_const_mul_complex {M : Time → Ω → ℂ}
    (h : Martingale M F P) (c : ℂ) :
    Martingale (fun t ω => c * M t ω) F P :=
  martingale_continuousLinearMap F M h (ContinuousLinearMap.mul ℝ ℂ c)

private def contourAngleMeasure : Measure ℝ :=
  volume.restrict (Ioc 0 (2 * Real.pi))

private instance : IsFiniteMeasure contourAngleMeasure :=
  Real.isFiniteMeasure_restrict_Ioc _ _

private theorem circleIntegral_eq_angleIntegral (c : ℂ) (r : ℝ) (f : ℂ → ℂ) :
    circleIntegral f c r = ∫ θ, deriv (circleMap c r) θ * f (circleMap c r θ) ∂contourAngleMeasure := by
  rw [circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  rfl

private theorem measurable_circleTangent (c : ℂ) (r : ℝ) :
    Measurable (deriv (circleMap c r)) := by
  rw [show deriv (circleMap c r) = fun θ => circleMap 0 r θ * Complex.I
    from funext (deriv_circleMap c r)]
  exact ((continuous_circleMap 0 r).mul continuous_const).measurable

private theorem norm_circleTangent (c : ℂ) (r θ : ℝ) :
    ‖deriv (circleMap c r) θ‖ = |r| := by
  rw [deriv_circleMap, norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero]

private theorem circleMap_mem_sphere (c : ℂ) (r θ : ℝ) :
    circleMap c r θ ∈ Metric.sphere c |r| := by
  rw [← range_circleMap]
  exact mem_range_self θ

/-- Fixed circle integration of a jointly past-measurable family of
bounded complex martingales preserves the martingale property.
The input may already be stopped on a common bounded window. -/
theorem martingale_circleIntegral_of_bounded {c : ℂ} {r : ℝ} {H : Time → Ω → ℂ → ℂ}
    (hJoint : ∀ t, @Measurable (Ω × ℂ) ℂ ((F t).prod inferInstance) inferInstance
      (fun q => H t q.1 q.2))
    (hBound : ∀ t, ∃ C : ℝ, ∀ ω z, z ∈ Metric.sphere c |r| → ‖H t ω z‖ ≤ C)
    (hM : ∀ z, z ∈ Metric.sphere c |r| → Martingale (fun t ω => H t ω z) F P) :
    Martingale (fun t ω => circleIntegral (H t ω) c r) F P := by
  simp_rw [circleIntegral_eq_angleIntegral]
  apply martingale_integral_parameter_of_bounded contourAngleMeasure
  · intro t
    let : MeasurableSpace Ω := F t
    change Measurable (fun q : Ω × ℝ => deriv (circleMap c r) q.2 * H t q.1 (circleMap c r q.2))
    exact ((measurable_circleTangent c r).comp measurable_snd).mul
      ((hJoint t).comp (measurable_fst.prodMk ((continuous_circleMap c r).measurable.comp measurable_snd)))
  · intro t
    obtain ⟨C, hC⟩ := hBound t
    refine ⟨|r| * C, fun ω θ => ?_⟩
    rw [norm_mul, norm_circleTangent]
    exact mul_le_mul_of_nonneg_left (hC ω _ (circleMap_mem_sphere c r θ)) (abs_nonneg r)
  · exact Eventually.of_forall fun θ =>
      martingale_const_mul_complex (hM _ (circleMap_mem_sphere c r θ)) _

private def angleLift (c : ℂ) (r : ℝ) (f : ℂ → ℂ) (θ : ℝ) : ℂ :=
  deriv (circleMap c r) θ * f (circleMap c r θ)

private theorem measurable_angleLift_at_past {c : ℂ} {r : ℝ} {t : Time} {H : Ω → ℂ → ℂ}
    (hH : @Measurable (Ω × ℂ) ℂ ((F t).prod inferInstance) inferInstance
      (fun q => H q.1 q.2)) :
    @Measurable (Ω × ℝ) ℂ ((F t).prod inferInstance) inferInstance
      (fun q => angleLift c r (H q.1) q.2) := by
  let : MeasurableSpace Ω := F t
  exact ((measurable_circleTangent c r).comp measurable_snd).mul
    (hH.comp (measurable_fst.prodMk ((continuous_circleMap c r).measurable.comp measurable_snd)))

private theorem doubleCircleIntegral_eq_productAngleIntegral (c d : ℂ) (r s : ℝ) (B : ℂ → ℂ → ℂ)
    (hB : Integrable (fun a : ℝ × ℝ =>
      (deriv (circleMap c r) a.1 * deriv (circleMap d s) a.2) *
        B (circleMap c r a.1) (circleMap d s a.2))
      (contourAngleMeasure.prod contourAngleMeasure)) :
    circleIntegral (fun z => circleIntegral (B z) d s) c r =
      ∫ a : ℝ × ℝ, (deriv (circleMap c r) a.1 * deriv (circleMap d s) a.2) *
        B (circleMap c r a.1) (circleMap d s a.2)
        ∂contourAngleMeasure.prod contourAngleMeasure := by
  rw [integral_prod _ hB]
  simp_rw [circleIntegral_eq_angleIntegral]
  apply integral_congr_ae
  refine Eventually.of_forall fun θ => ?_
  dsimp only
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun _ => by ring

set_option maxHeartbeats 700000 in
/-- Double fixed-circle integration transports the compensated bilinear
product martingale. Each circle can have its own center and radius.
All bounds are uniform on the two contours at each observation time. -/
theorem martingale_circleIntegral_mul_sub_doubleCircleIntegral_of_bounded
    {c d : ℂ} {r s : ℝ} {H G : Time → Ω → ℂ → ℂ} {B : Time → Ω → ℂ → ℂ → ℂ}
    (hH : ∀ t, @Measurable (Ω × ℂ) ℂ ((F t).prod inferInstance) inferInstance
      (fun q => H t q.1 q.2))
    (hG : ∀ t, @Measurable (Ω × ℂ) ℂ ((F t).prod inferInstance) inferInstance
      (fun q => G t q.1 q.2))
    (hB : ∀ t, @Measurable (Ω × (ℂ × ℂ)) ℂ ((F t).prod inferInstance) inferInstance
      (fun q => B t q.1 q.2.1 q.2.2))
    (hHB : ∀ t, ∃ C : ℝ, ∀ ω z, z ∈ Metric.sphere c |r| → ‖H t ω z‖ ≤ C)
    (hGB : ∀ t, ∃ C : ℝ, ∀ ω w, w ∈ Metric.sphere d |s| → ‖G t ω w‖ ≤ C)
    (hBB : ∀ t, ∃ C : ℝ, ∀ ω z w, z ∈ Metric.sphere c |r| → w ∈ Metric.sphere d |s| →
      ‖B t ω z w‖ ≤ C)
    (hM : ∀ z, z ∈ Metric.sphere c |r| → ∀ w, w ∈ Metric.sphere d |s| →
      Martingale (fun t ω => H t ω z * G t ω w - B t ω z w) F P) :
    Martingale (fun t ω => circleIntegral (H t ω) c r * circleIntegral (G t ω) d s -
      circleIntegral (fun z => circleIntegral (B t ω z) d s) c r) F P := by
  let X (t : Time) (ω : Ω) := angleLift c r (H t ω)
  let Y (t : Time) (ω : Ω) := angleLift d s (G t ω)
  let Z (t : Time) (ω : Ω) (a : ℝ × ℝ) :=
    (deriv (circleMap c r) a.1 * deriv (circleMap d s) a.2) *
      B t ω (circleMap c r a.1) (circleMap d s a.2)
  let D (t : Time) (ω : Ω) (a : ℝ × ℝ) := X t ω a.1 * Y t ω a.2 - Z t ω a
  have hX (t : Time) : @Measurable (Ω × ℝ) ℂ ((F t).prod inferInstance) inferInstance
      (fun q => X t q.1 q.2) := measurable_angleLift_at_past (F := F) (hH t)
  have hY (t : Time) : @Measurable (Ω × ℝ) ℂ ((F t).prod inferInstance) inferInstance
      (fun q => Y t q.1 q.2) := measurable_angleLift_at_past (F := F) (hG t)
  have hZ (t : Time) : @Measurable (Ω × (ℝ × ℝ)) ℂ ((F t).prod inferInstance) inferInstance
      (fun q => Z t q.1 q.2) := by
    let : MeasurableSpace Ω := F t
    have h₁ : Measurable (fun q : Ω × (ℝ × ℝ) => q.2.1) :=
      measurable_fst.comp measurable_snd
    have h₂ : Measurable (fun q : Ω × (ℝ × ℝ) => q.2.2) :=
      measurable_snd.comp measurable_snd
    exact (((measurable_circleTangent c r).comp h₁).mul
      ((measurable_circleTangent d s).comp h₂)).mul
      ((hB t).comp (measurable_fst.prodMk
        (((continuous_circleMap c r).measurable.comp h₁).prodMk
          ((continuous_circleMap d s).measurable.comp h₂))))
  have hD (t : Time) : @Measurable (Ω × (ℝ × ℝ)) ℂ ((F t).prod inferInstance) inferInstance
      (fun q => D t q.1 q.2) := by
    let : MeasurableSpace Ω := F t
    exact (((hX t).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      ((hY t).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))).sub (hZ t)
  have hbX (t : Time) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ω θ, ‖X t ω θ‖ ≤ C := by
    obtain ⟨C, hC⟩ := hHB t
    refine ⟨|r| * max C 0, by positivity, fun ω θ => ?_⟩
    change ‖deriv (circleMap c r) θ * H t ω (circleMap c r θ)‖ ≤ _
    rw [norm_mul, norm_circleTangent]
    exact mul_le_mul_of_nonneg_left
      ((hC ω _ (circleMap_mem_sphere c r θ)).trans (le_max_left _ _)) (abs_nonneg r)
  have hbY (t : Time) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ω θ, ‖Y t ω θ‖ ≤ C := by
    obtain ⟨C, hC⟩ := hGB t
    refine ⟨|s| * max C 0, by positivity, fun ω θ => ?_⟩
    change ‖deriv (circleMap d s) θ * G t ω (circleMap d s θ)‖ ≤ _
    rw [norm_mul, norm_circleTangent]
    exact mul_le_mul_of_nonneg_left
      ((hC ω _ (circleMap_mem_sphere d s θ)).trans (le_max_left _ _)) (abs_nonneg s)
  have hbZ (t : Time) : ∃ C : ℝ, ∀ ω a, ‖Z t ω a‖ ≤ C := by
    obtain ⟨C, hC⟩ := hBB t
    refine ⟨(|r| * |s|) * C, fun ω a => ?_⟩
    dsimp only [Z]
    simp only [norm_mul, norm_circleTangent]
    exact mul_le_mul_of_nonneg_left
      (hC ω _ _ (circleMap_mem_sphere c r a.1) (circleMap_mem_sphere d s a.2)) (by positivity)
  have hbP (t : Time) : ∃ C : ℝ, ∀ ω (a : ℝ × ℝ), ‖X t ω a.1 * Y t ω a.2‖ ≤ C := by
    obtain ⟨C₁, h₁, hXb⟩ := hbX t
    obtain ⟨C₂, h₂, hYb⟩ := hbY t
    refine ⟨C₁ * C₂, fun ω a => ?_⟩
    rw [norm_mul]
    exact mul_le_mul (hXb ω a.1) (hYb ω a.2) (norm_nonneg _) h₁
  have hbD (t : Time) : ∃ C : ℝ, ∀ ω a, ‖D t ω a‖ ≤ C := by
    obtain ⟨C₁, h₁⟩ := hbP t
    obtain ⟨C₂, h₂⟩ := hbZ t
    exact ⟨C₁ + C₂, fun ω a => (norm_sub_le _ _).trans (add_le_add (h₁ ω a) (h₂ ω a))⟩
  have hDM (a : ℝ × ℝ) : Martingale (fun t ω => D t ω a) F P := by
    let θ := deriv (circleMap c r) a.1
    let φ := deriv (circleMap d s) a.2
    let z := circleMap c r a.1
    let w := circleMap d s a.2
    have he : (fun t ω => D t ω a) =
        fun t ω => (θ * φ) * (H t ω z * G t ω w - B t ω z w) := by
      funext t ω
      dsimp [D, X, Y, Z, angleLift, θ, φ, z, w]
      ring
    rw [he]
    exact martingale_const_mul_complex
      (hM z (circleMap_mem_sphere c r a.1) w (circleMap_mem_sphere d s a.2)) (θ * φ)
  have hm := martingale_integral_parameter_of_bounded (contourAngleMeasure.prod contourAngleMeasure)
    hD hbD (Eventually.of_forall hDM)
  have he : (fun t ω => ∫ a, D t ω a ∂contourAngleMeasure.prod contourAngleMeasure) =
      fun t ω => circleIntegral (H t ω) c r * circleIntegral (G t ω) d s -
        circleIntegral (fun z => circleIntegral (B t ω z) d s) c r := by
    funext t ω
    have hXm : Measurable (X t ω) := (hX t).comp (measurable_const.prodMk measurable_id)
    have hYm : Measurable (Y t ω) := (hY t).comp (measurable_const.prodMk measurable_id)
    have hZm : Measurable (Z t ω) := (hZ t).comp (measurable_const.prodMk measurable_id)
    obtain ⟨CP, hCP⟩ := hbP t
    obtain ⟨CZ, hCZ⟩ := hbZ t
    have hiP : Integrable (fun a : ℝ × ℝ => X t ω a.1 * Y t ω a.2)
        (contourAngleMeasure.prod contourAngleMeasure) :=
      integrable_of_measurable_of_bounded
        ((hXm.comp measurable_fst).mul (hYm.comp measurable_snd)) (hCP ω)
    have hiZ : Integrable (Z t ω) (contourAngleMeasure.prod contourAngleMeasure) :=
      integrable_of_measurable_of_bounded hZm (hCZ ω)
    change (∫ a, X t ω a.1 * Y t ω a.2 - Z t ω a
      ∂contourAngleMeasure.prod contourAngleMeasure) = _
    rw [integral_sub hiP hiZ, integral_prod_mul,
      doubleCircleIntegral_eq_productAngleIntegral c d r s (B t ω) hiZ]
    rw [circleIntegral_eq_angleIntegral c r (H t ω), circleIntegral_eq_angleIntegral d s (G t ω)]
    rfl
  rw [← he]
  exact hm

/-- Joint continuity of the path on the time–angle plane gives continuity
of its integrated time path. -/
theorem continuous_circleIntegral_of_continuous_angleLift {c : ℂ} {r : ℝ}
    {H : Time → ℂ → ℂ} (h : Continuous (fun q : Time × ℝ => H q.1 (circleMap c r q.2))) :
    Continuous (fun t => circleIntegral (H t) c r) := by
  simp only [circleIntegral, smul_eq_mul]
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
  · have ht : Continuous (fun q : Time × ℝ => deriv (circleMap c r) q.2) := by
      simp_rw [deriv_circleMap]
      exact ((continuous_circleMap 0 r).comp continuous_snd).mul continuous_const
    exact ht.mul h
  · exact continuous_const

end GLNSpde
