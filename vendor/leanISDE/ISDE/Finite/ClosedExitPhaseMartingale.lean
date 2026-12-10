import ISDE.Finite.AdaptedIntegralProduct
import ISDE.Finite.ContinuousProcessMeasurability
import ISDE.Finite.ComplexPhasePrimitive
import ISDE.Finite.StrictDoobCompactExit

/-! On a bounded closed exit, the ordinary phase multiplier removes
the drift of the complex trigonometric test martingale. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

set_option maxHeartbeats 1400000 in
/-- Eventwise compensation of the complex phase up to a compact exit.
The test residual M is the actual martingale after stopping. The proof
uses the ordinary product rule for its time-integral term. -/
theorem setIntegral_closedExit_phase_eq (ℱ : Filtration ℝ≥0 mΩ)
    (q : ℝ≥0 → Ω → ℝ) (hqa : StronglyAdapted ℱ q)
    (hqc : ∀ᵐ w ∂P, Continuous (fun t => q t w)) (T : ℝ≥0)
    (b U V M : ℝ≥0 → Ω → ℂ)
    (hba : StronglyAdapted ℱ b) (hUa : StronglyAdapted ℱ U) (hVa : StronglyAdapted ℱ V)
    (hbc : ∀ᵐ w ∂P, Continuous (fun t => b t w))
    (hUc : ∀ᵐ w ∂P, Continuous (fun t => U t w))
    (hVc : ∀ᵐ w ∂P, Continuous (fun t => V t w))
    (hVd : ∀ᵐ w ∂P, ∀ r : ℝ, 0 < r →
      HasDerivAt (fun y : ℝ => V y.toNNReal w) (b r.toNNReal w * V r.toNNReal w) r)
    (hM : Martingale M ℱ P) (hMc : ∀ᵐ w ∂P, Continuous (fun t => M t w))
    (K C B L : ℝ)
    (hKb : ∀ᵐ w ∂P, ∀ t ≤ boundedClosedExitTime q T w, ‖b t w‖ ≤ K)
    (hCb : ∀ᵐ w ∂P, ∀ t ≤ T, ‖U t w‖ ≤ C)
    (hBb : ∀ᵐ w ∂P, ∀ t ≤ T, ‖V t w‖ ≤ B)
    (hLb : ∀ᵐ w ∂P, ∀ t, ‖M t w‖ ≤ L)
    (hSpec : ∀ᵐ w ∂P, ∀ t,
      let ρ := boundedClosedExitTime q T w
      M t w = U (min t ρ) w -
        (∫ r in Ioc (0:ℝ) ((min t ρ):ℝ), -(b r.toNNReal w * U r.toNNReal w)))
    {s t : ℝ≥0} (hst : s ≤ t) (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
    let ρ := boundedClosedExitTime q T
    (∫ w in A, V (min t (ρ w)) w * U (min t (ρ w)) w ∂P) =
      ∫ w in A, V (min s (ρ w)) w * U (min s (ρ w)) w ∂P := by
  dsimp only
  let ρ := boundedClosedExitTime q T
  let Vs := closedExitStopped q T V
  let Us := closedExitStopped q T U
  let a (r : ℝ≥0) (w : Ω) := if r ≤ ρ w then b r w * V r w else 0
  have hρm : AEMeasurable ρ P := aemeasurable_boundedClosedExitTime ℱ q hqa hqc T
  have hVse := ae_closedExitStopped_eq q T hqc V hVc
  have hUse := ae_closedExitStopped_eq q T hqc U hUc
  have hVsa := stronglyAdapted_closedExitStopped ℱ q hqa T V hVa
  have hUsa := stronglyAdapted_closedExitStopped ℱ q hqa T U hUa
  have hVsb : ∀ᵐ w ∂P, ∀ t, ‖Vs t w‖ ≤ B := by
    filter_upwards [hVse,hBb] with w he hb u
    rw [show Vs u w = _ from he u]
    exact hb _ ((min_le_right _ _).trans (boundedClosedExitTime_le q T w))
  have hUsb : ∀ᵐ w ∂P, ∀ t, ‖Us t w‖ ≤ C := by
    filter_upwards [hUse,hCb] with w he hb u
    rw [show Us u w = _ from he u]
    exact hb _ ((min_le_right _ _).trans (boundedClosedExitTime_le q T w))
  have hB0 : 0 ≤ B := by
    obtain ⟨w,hw⟩ := hBb.exists
    exact (norm_nonneg _).trans (hw 0 zero_le)
  have hK0 : 0 ≤ K := by
    obtain ⟨w,hw⟩ := hKb.exists
    exact (norm_nonneg _).trans (hw 0 zero_le)
  have hA_b : ∀ᵐ w ∂P, ∀ r, ‖a r w‖ ≤ K*B := by
    filter_upwards [hKb,hBb] with w hk hb r
    by_cases hr : r ≤ ρ w
    · rw [show a r w = b r w * V r w from if_pos hr,norm_mul]
      exact mul_le_mul (hk r hr) (hb r (hr.trans (boundedClosedExitTime_le q T w))) (norm_nonneg _) hK0
    · simp only [a, if_neg hr, norm_zero]
      exact mul_nonneg hK0 hB0
  have hAa (r : ℝ≥0) : AEStronglyMeasurable[ℱ r] (a r) P :=
    aestronglyMeasurable_ite_le_boundedClosedExitTime ℱ q hqa hqc T r
      ((hba r).mul (hVa r)).aestronglyMeasurable
  have hA_joint : AEStronglyMeasurable (fun p : ℝ × Ω => a p.1.toNNReal p.2) (volume.prod P) := by
    let f (r : ℝ≥0) (w : Ω) := b r w * V r w
    have hFm (r : ℝ≥0) : Measurable (f r) := (((hba r).mul (hVa r)).mono (ℱ.le r)).measurable
    have hFc : ∀ᵐ w ∂P, Continuous (fun r => f r w) := by
      filter_upwards [hbc,hVc] with w hb hv
      exact hb.mul hv
    let S := {p : ℝ × Ω | p.1.toNNReal ≤ hρm.mk ρ p.2}
    have hS : MeasurableSet S := measurableSet_le
      (continuous_real_toNNReal.measurable.comp measurable_fst) (hρm.measurable_mk.comp measurable_snd)
    apply ((aestronglyMeasurable_uncurry_realTime_of_aeContinuous f hFm hFc).indicator hS).congr
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := P)).ae hρm.ae_eq_mk]
      with p hp
    simp only [indicator, S, mem_setOf_eq, a, f, ← hp]
  have hM_joint := aestronglyMeasurable_uncurry_realTime_of_aeContinuous M
    (fun r => ((hM.stronglyAdapted r).mono (ℱ.le r)).measurable) hMc
  have hPath : ∀ᵐ w ∂P,
      Vs t w - Vs s w = (∫ r in Ioc (s:ℝ) (t:ℝ), a r.toNNReal w) ∧
      Vs t w * Us t w - Vs s w * Us s w =
        Vs t w * M t w - Vs s w * M s w -
          (∫ r in Ioc (s:ℝ) (t:ℝ), a r.toNNReal w * M r.toNNReal w) := by
    filter_upwards [hVse,hUse,hbc,hUc,hVc,hVd,hSpec] with w hve hue hbc huc hvc hvd he
    let stop (u : ℝ≥0) := min u (ρ w)
    let J := complexPhasePrimitive (fun r => b r w) (fun r => U r w)
    have hm (u : ℝ≥0) : M u w = U (stop u) w - J (stop u) := he u
    obtain ⟨ha,hc⟩ := complexPhasePrimitive_increments (fun r => b r w) (fun r => U r w) (fun r => V r w)
      hbc huc hvc hvd (stop s) (stop t) (min_le_min_right _ hst)
    have ha' : V (stop t) w - V (stop s) w = ∫ r in Ioc (s:ℝ) (t:ℝ), a r.toNNReal w := by
      rw [ha,setIntegral_Ioc_min_eq_indicator s t (ρ w) hst (fun r => b r.toNNReal w * V r.toNNReal w)]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r _
      change (if r ≤ (ρ w:ℝ) then _ else (0:ℂ)) =
        (if r.toNNReal ≤ ρ w then _ else (0:ℂ))
      simp only [Real.toNNReal_le_iff_le_coe]
    have hc' : V (stop t) w * J (stop t) - V (stop s) w * J (stop s) =
        -(∫ r in Ioc (s:ℝ) (t:ℝ), a r.toNNReal w * M r.toNNReal w) := by
      change (V (stop t) w * complexPhasePrimitive _ _ (stop t) -
        V (stop s) w * complexPhasePrimitive _ _ (stop s)) = _
      rw [hc,setIntegral_Ioc_min_eq_indicator s t (ρ w) hst
        (fun r => b r.toNNReal w * V r.toNNReal w * (J r.toNNReal - U r.toNNReal w)),
        ← integral_neg]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r _
      change (if r ≤ (ρ w:ℝ) then b r.toNNReal w * V r.toNNReal w *
        (J r.toNNReal - U r.toNNReal w) else 0) = -(a r.toNNReal w * M r.toNNReal w)
      by_cases hr : r.toNNReal ≤ ρ w
      · have he := hm r.toNNReal
        rw [show stop r.toNNReal = r.toNNReal from min_eq_left hr] at he
        rw [ite_eq_left (Real.toNNReal_le_iff_le_coe.mp hr), show a r.toNNReal w = _ from ite_eq_left hr, he]
        ring
      · rw [ite_eq_right (fun h => hr (Real.toNNReal_le_iff_le_coe.mpr h)),
          show a r.toNNReal w = _ from ite_eq_right hr]
        simp
    refine ⟨?_,?_⟩
    · rw [show Vs t w = _ from hve t, show Vs s w = _ from hve s]
      exact ha'
    · rw [show Vs t w = _ from hve t, show Vs s w = _ from hve s,
        show Us t w = _ from hue t, show Us s w = _ from hue s]
      change V (stop t) w * U (stop t) w - V (stop s) w * U (stop s) w = _
      have hgT : U (stop t) w = M t w + J (stop t) := sub_eq_iff_eq_add.mp (hm t).symm
      have hgS : U (stop s) w = M s w + J (stop s) := sub_eq_iff_eq_add.mp (hm s).symm
      rw [hgT,hgS]
      calc
        _ = V (stop t) w * M t w - V (stop s) w * M s w +
            (V (stop t) w * J (stop t) - V (stop s) w * J (stop s)) := by ring
        _ = _ := by rw [hc']; rfl
  have hProd := setIntegral_adaptedIntegral_mul_martingale ℱ M Vs hM hVsa
    a hAa hst A hA (K*B) L B hA_b hLb hVsb hA_joint hM_joint (hPath.mono fun _ h => h.1)
  have hVm (u : ℝ≥0) (F : ℝ≥0 → Ω → ℂ) (hF : StronglyAdapted ℱ F) (C' : ℝ)
      (hFb : ∀ᵐ w ∂P, ∀ t, ‖F t w‖ ≤ C') :
      Integrable (fun w => Vs u w * F u w) P := by
    apply (integrable_const (B*C')).mono'
      ((((hVsa u).mul (hF u)).mono (ℱ.le u)).aestronglyMeasurable)
    filter_upwards [hVsb,hFb] with w hv hf
    change ‖Vs u w * F u w‖ ≤ B * C'
    rw [norm_mul]
    exact mul_le_mul (hv u) (hf u) (norm_nonneg _) hB0
  have hUi (u : ℝ≥0) := hVm u Us hUsa C hUsb
  have hMi (u : ℝ≥0) := hVm u M hM.stronglyAdapted L hLb
  have hAi : Integrable (fun w => ∫ r in Ioc (s:ℝ) (t:ℝ), a r.toNNReal w * M r.toNNReal w) P := by
    have he : (fun w => Vs t w * M t w - Vs s w * M s w -
        (Vs t w * Us t w - Vs s w * Us s w)) =ᵐ[P]
        (fun w => ∫ r in Ioc (s:ℝ) (t:ℝ), a r.toNNReal w * M r.toNNReal w) := by
      filter_upwards [hPath] with w he
      rw [he.2]
      ring
    exact (((hMi t).sub (hMi s)).sub ((hUi t).sub (hUi s))).congr he
  have hInt : (∫ w in A, Vs t w * Us t w ∂P) = ∫ w in A, Vs s w * Us s w ∂P := by
    apply sub_eq_zero.mp
    calc
      _ = ∫ w in A, Vs t w * Us t w - Vs s w * Us s w ∂P :=
        (integral_sub (hUi t).integrableOn (hUi s).integrableOn).symm
      _ = ∫ w in A, (Vs t w * M t w - Vs s w * M s w) -
          (∫ r in Ioc (s:ℝ) (t:ℝ), a r.toNNReal w * M r.toNNReal w) ∂P :=
        integral_congr_ae (ae_restrict_of_ae (hPath.mono fun _ he => he.2))
      _ = (∫ w in A, Vs t w * M t w - Vs s w * M s w ∂P) -
          (∫ w in A, (∫ r in Ioc (s:ℝ) (t:ℝ), a r.toNNReal w * M r.toNNReal w) ∂P) :=
        integral_sub ((hMi t).sub (hMi s)).integrableOn hAi.integrableOn
      _ = 0 := by
        rw [integral_sub (hMi t).integrableOn (hMi s).integrableOn, hProd, sub_self]
  have hEq (u : ℝ≥0) :
      (∫ w in A, Vs u w * Us u w ∂P) =
        ∫ w in A, V (min u (ρ w)) w * U (min u (ρ w)) w ∂P := by
    apply integral_congr_ae
    apply ae_restrict_of_ae
    filter_upwards [hVse,hUse] with w hv hu
    exact congrArg₂ (·*·) (hv u) (hu u)
  exact (hEq t).symm.trans (hInt.trans (hEq s))

end ISDE.Finite
