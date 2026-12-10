import ISDE.Characteristic.FiniteSmoothedMassBound
import ISDE.Characteristic.SmoothedMassBalance
import ISDE.Characteristic.SmoothedMassBorelCantelli
import ISDE.Characteristic.MixedStrictMass
import ISDE.StateApprox
import ISDE.ExactEquilibriumLift

/-! Equation (121) of arXiv:2408.00717v2 for every enhanced start.
At ties or zero particles the logarithmic mass observable is smooth,
so the same interaction cancellation is available before the limit. -/

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace ISDE

private theorem smoothedMassResidual_crossing_le_of_isScalingLimit {η : ℝ} (F : FiniteSystem η)
    {P : MarkovSemigroup OmegaPlus} (Q : PathFamily P) (hScale : IsScalingLimit F Q)
    (a : OmegaPlus) {ε : ℝ} (hε : 0 < ε) (T : Time) {δ : ℝ} (hδ : 0 < δ) {R : ℝ}
    (hR : (gamma a : ℝ) + 1 < R) :
    (pointLaw Q a).toMeasure.real {p | ∃ t ≤ T, δ < ‖smoothedMassResidual η ε t p‖} ≤
      8 * ε * R * (T : ℝ) / δ ^ 2 +
        ((gamma a : ℝ) + 1 + (T : ℝ) / 2) * Real.exp (max 0 (-η / 2) * (T : ℝ)) / R := by
  let _ := polishSpace_path OmegaPlus
  let x := approximateScaled a
  let b := (gamma a : ℝ) + 1
  let ν (n : ℕ) := scaledPathLaw F n (x n)
  let G : Set (Path OmegaPlus) := {p | ∃ t ≤ T, δ < ‖smoothedMassResidual η ε t p‖}
  let E := Real.exp (max 0 (-η / 2) * (T : ℝ))
  let c := 8 * ε * R * (T : ℝ) / δ ^ 2 + (b + (T : ℝ) / 2) * E / R
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hRp : 0 < R := hb.trans_lt hR
  let R₀ : Time := ⟨R, hRp.le⟩
  have hx : Tendsto (fun n => embedScaled (x n)) atTop (𝓝 a) :=
    tendsto_embedScaled_approximateScaled a
  have hW : Tendsto ν atTop (𝓝 (pointLaw Q a)) := (hScale a x hx).1
  have hInit : Tendsto (fun n => (gamma (embedScaled (x n)) : ℝ)) atTop (𝓝 (gamma a : ℝ)) :=
    ((NNReal.continuous_coe.comp continuous_gamma).tendsto a).comp hx
  have hInit' : ∀ᶠ n in atTop, (gamma (embedScaled (x n)) : ℝ) ≤ b :=
    (hInit.eventually (Iio_mem_nhds (show (gamma a : ℝ) < b by
      exact lt_add_one _))).mono fun _ h => h.le
  have hN : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop :
        Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop)
  have hDen : Tendsto (fun n : ℕ => (2 : ℝ) * ((n + 1 : ℕ) : ℝ) * ε) atTop atTop :=
    (hN.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_mul_const hε
  have hRank : ∀ᶠ n : ℕ in atTop, (T : ℝ) * R / (2 * ((n + 1 : ℕ) : ℝ) * ε) ≤ δ / 2 :=
    ((tendsto_const_nhds.div_atTop hDen : Tendsto
      (fun n : ℕ => (T : ℝ) * R / (2 * ((n + 1 : ℕ) : ℝ) * ε)) atTop (𝓝 0)).eventually
        (Iio_mem_nhds (by positivity : (0 : ℝ) < δ / 2))).mono fun _ h => h.le
  have hBound : ∀ᶠ n in atTop, (ν n).toMeasure.real G ≤ c := by
    filter_upwards [hInit', hRank] with n hn hrank
    have hStart : gamma (embedScaled (x n)) ≤ R₀ := NNReal.coe_le_coe.mp (hn.trans hR.le)
    apply (scaledPathLaw_smoothedMassResidual_crossing_le F n (x n) hε T R₀
      (NNReal.coe_pos.mp hRp) hStart hδ hrank).trans
    apply add_le_add (le_refl _)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (add_le_add_left hn ((T : ℝ) / 2)) (Real.exp_nonneg _)) hRp.le
  have hBound' : ∀ᶠ n in atTop, (ν n).toMeasure G ≤ ENNReal.ofReal c := by
    filter_upwards [hBound] with n hn
    have h := ENNReal.ofReal_le_ofReal hn
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
    exact h
  have hLim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hW
    (isOpen_smoothedMassResidual_crossing η hε T δ)
  have hTop : (pointLaw Q a).toMeasure G ≤ ENNReal.ofReal c := by
    apply hLim.trans
    refine Filter.liminf_le_of_le (hf := ⟨⊥, Eventually.of_forall fun _ => bot_le⟩) ?_
    intro l hl
    obtain ⟨n, hnl, hnc⟩ := (hl.and hBound').exists
    exact hnl.trans hnc
  have hc : 0 ≤ c := by dsimp [c, E]; positivity
  change (pointLaw Q a).toMeasure.real G ≤ c
  simpa only [Measure.real, ENNReal.toReal_ofReal hc] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hTop




theorem ae_exactMass_positive_of_isScalingLimit_all_starts {η : ℝ} (F : FiniteSystem η)
    {P : MarkovSemigroup OmegaPlus} (Q : PathFamily P) (hScale : IsScalingLimit F Q)
    (a : OmegaPlus) :
    ∀ᵐ p ∂(pointLaw Q a).toMeasure, ∀ t > 0, MassIsExact (p t) := by
  let b := (gamma a : ℝ) + 1
  have hb : 0 ≤ b := by dsimp [b]; positivity
  let C (T : Time) := (b + (T : ℝ) / 2) * Real.exp (max 0 (-η / 2) * (T : ℝ))
  have hB : ∀ (ε : ℝ), 0 < ε → ∀ (T : Time) (δ : ℝ), 0 < δ →
      ∀ R : ℝ, b < R →
      (pointLaw Q a).toMeasure.real {p | ∃ t ≤ T, δ < ‖smoothedMassResidual η ε t p‖} ≤
        8 * ε * R * (T : ℝ) / δ ^ 2 + C T / R :=
    fun _ hε T _ hδ _ hR => smoothedMassResidual_crossing_le_of_isScalingLimit F Q hScale a hε T hδ hR
  have hSmall := ae_tendsto_smoothedMassError (pointLaw Q a).toMeasure hb C (smoothedMassResidual η) hB
  have hε : Tendsto smoothedMassScale atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_smoothedMassScale,
      Eventually.of_forall smoothedMassScale_pos⟩
  filter_upwards [hSmall] with p hp
  apply massIsExact_positive_of_smoothed_balance η p smoothedMassScale smoothedMassScale_pos
    tendsto_smoothedMassScale
    (fun n t => smoothedMassDefect (smoothedMassScale n) (p t))
    (fun n t => smoothedTraceTail (smoothedMassScale n) (p t))
    (fun n t => smoothedMassResidual η (smoothedMassScale n) t p)
    (fun n => (continuous_smoothedTraceTail (smoothedMassScale_pos n)).comp p.continuous)
    (fun n t => smoothedTraceTail_nonneg (smoothedMassScale_pos n) (p t))
    (fun n t => smoothedTraceTail_le_gamma (smoothedMassScale_pos n) (p t))
    (fun t => (tendsto_smoothedMassDefect_zero (p t)).comp hε)
    (fun t => (tendsto_smoothedTraceTail_zero (p t)).comp hε)
    hp
  intro n t
  unfold smoothedMassResidual
  ring

/-- All positive times have exact mass on one event, also for an
arbitrary initial probability law on the enhanced state. -/
theorem ae_exactMass_positive_pathLaw_of_isScalingLimit_all_starts {η : ℝ} (F : FiniteSystem η)
    {P : MarkovSemigroup OmegaPlus} (Q : PathFamily P) (hScale : IsScalingLimit F Q)
    (m : ProbabilityMeasure OmegaPlus) :
    ∀ᵐ p ∂(pathLaw Q m).toMeasure, ∀ t > 0, MassIsExact (p t) := by
  have hLaw : (pathLaw Q m).toMeasure = Q.kernel ∘ₘ m.toMeasure := rfl
  rw [hLaw]
  apply Measure.ae_comp_of_ae_ae measurableSet_positiveExactMassPaths
  apply Eventually.of_forall
  intro a
  exact ae_exactMass_positive_of_isScalingLimit_all_starts F Q hScale a

/-- Every strictly positive time marginal of the enhanced scaling limit
is supported on the exact mass graph. -/
theorem ae_exactMass_timeLaw_of_isScalingLimit_all_starts {η : ℝ} (F : FiniteSystem η)
    {P : MarkovSemigroup OmegaPlus} (Q : PathFamily P) (hScale : IsScalingLimit F Q)
    (m : ProbabilityMeasure OmegaPlus) (t : Time) (ht : 0 < t) :
    ∀ᵐ a ∂(timeLaw (pathLaw Q m) t).toMeasure, MassIsExact a := by
  have h := (ae_exactMass_positive_pathLaw_of_isScalingLimit_all_starts F Q hScale m).mono
    (fun _ hp => hp t ht)
  rw [timeLaw, ProbabilityMeasure.toMeasure_map]
  exact (ae_map_iff (ContinuousMap.measurable_eval t).aemeasurable measurableSet_massIsExact).mpr h

end ISDE
