module

public import GLNSpde.Finite.ClosedLogPath

/-! The finite largest-coordinate lower bound used for the behavior of the
positive transition laws at infinity. -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory InterlacingDiffusions
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace GLNSpde

open Draft

/-- The interaction contributions to the largest log coordinate are
nonnegative. This keeps the exact ordered-row convention of (7). -/
theorem glLogParticleDrift_largest_lower (θ : ℝ) {n : ℕ} (z : StrictY (n + 1)) :
    (θ - 1) / 2 ≤ glLogParticleDrift θ z.val (0 : Fin (n + 1)).rev := by
  unfold glLogParticleDrift
  apply le_add_of_nonneg_right
  apply Finset.sum_nonneg
  intro j hj
  apply inv_nonneg.mpr
  apply sub_nonneg.mpr
  rw [← Real.exp_zero]
  apply Real.exp_le_exp.mpr
  apply sub_nonneg.mpr
  apply z.property.monotone
  simpa only [Fin.rev_rev] using (Fin.rev_le_rev.mpr (Fin.zero_le j.rev))

/-- The largest physical coordinate, pathwise, is bounded below by its
initial value times a scalar geometric Brownian factor. -/
theorem strictCanonicalLog_largestPhysical_lower (θ : ℝ) {n : ℕ}
    (p : StrictLogPathSpace (n + 1)) (t : Time) :
    Real.exp ((strictLogPath p 0).val (0 : Fin (n + 1)).rev) *
      Real.exp (strictCanonicalLogDriver θ t p (0 : Fin (n + 1)).rev +
        ((θ - 1) / 2) * (t : ℝ)) ≤
      Real.exp ((strictLogPath p t).val (0 : Fin (n + 1)).rev) := by
  let i := (0 : Fin (n + 1)).rev
  have h := strictCanonicalLogDriver_equation θ p i t
  rw [strictCanonicalLogDriver_zero, Pi.zero_apply, sub_zero] at h
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hle : ((θ - 1) / 2) * (t : ℝ) ≤
      timeIntegral (fun r => glLogParticleDrift θ (strictLogPath p r).val i) t := by
    have hc : Continuous (fun r : ℝ => glLogParticleDrift θ (strictLogPath p r.toNNReal).val i) :=
      ((continuous_glLogParticleDrift_strict θ i).comp (strictLogPath p).continuous).comp
        continuous_real_toNNReal
    have hi : IntervalIntegrable (fun _ : ℝ => (θ - 1) / 2) volume 0 (t : ℝ) := intervalIntegrable_const
    have hj : IntervalIntegrable (fun r : ℝ => glLogParticleDrift θ (strictLogPath p r.toNNReal).val i)
        volume 0 (t : ℝ) := hc.intervalIntegrable 0 t
    have hmono := intervalIntegral.integral_mono_on t.coe_nonneg hi hj
      (fun r _ => glLogParticleDrift_largest_lower θ (strictLogPath p r.toNNReal))
    simpa only [timeIntegral, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using hmono
  change (strictLogPath p 0).val i + (strictCanonicalLogDriver θ t p i +
    (θ - 1) / 2 * (t : ℝ)) ≤ (strictLogPath p t).val i
  linarith

/-- The physical path lower bound expressed using the fixed common noise
at every realizable path. -/
theorem strictPhysicalReadout_largest_lower (θ : ℝ) {n : ℕ} (x : StrictY (n + 1))
    (w : LogRowPath (n + 1)) (hw : w ∈ range (canonicalLogNoiseFrom θ x)) (t : Time) :
    (expReverseRow x).val.val 0 *
      Real.exp (w t (0 : Fin (n + 1)).rev + ((θ - 1) / 2) * (t : ℝ)) ≤
      (expReverseLogPath (strictLogPath (totalCanonicalLogReadout θ x w).val) t).val 0 := by
  let p := totalCanonicalLogReadout θ x w
  have hp : canonicalLogNoiseFrom θ x p = w := canonicalLogNoiseFrom_readout_of_mem θ x hw
  have hp0 : (strictLogPath p.val 0).val = x.val := p.property
  have hpt := congrArg (fun q : LogRowPath (n + 1) => q t (0 : Fin (n + 1)).rev) hp
  change strictCanonicalLogDriver θ t p.val (0 : Fin (n + 1)).rev = _ at hpt
  have h := strictCanonicalLog_largestPhysical_lower θ p.val t
  rw [hp0, hpt] at h
  exact h

/-- Tests vanishing as the largest coordinate diverges also vanish in
expectation along such strictly positive starts, over a bounded time window. -/
theorem strictPhysicalTest_tendsto_zero_atInfinity_of_tail (θ : ℝ) {n : ℕ}
    (x : ℕ → StrictY (n + 1)) (t : ℕ → Time) (T : Time) (ht : ∀ k, t k ≤ T)
    (hx : Tendsto (fun k => (expReverseRow (x k)).val.val 0) atTop atTop)
    (f : WPlus (n + 1) →ᵇ ℝ) (hf : ∀ ε > (0 : ℝ), ∃ R, ∀ y, R < y.val 0 → ‖f y‖ < ε) :
    Tendsto (fun k => ∫ p : Path (WPlus (n + 1)), f (p (t k))
      ∂(strictCanonicalPhysicalLaw θ (x k) : Measure (Path (WPlus (n + 1))))) atTop (𝓝 0) := by
  let W := logWienerPathMeasure (n + 1)
  let Y (k : ℕ) (w : LogRowPath (n + 1)) :=
    expReverseLogPath (strictLogPath (totalCanonicalLogReadout θ (x k) w).val) (t k)
  have hY (k : ℕ) : Measurable (Y k) :=
    (ContinuousMap.measurable_eval (t k)).comp ((measurable_expReverseLogPath _).comp
      (strictLogPath_measurable.comp (measurable_subtype_coe.comp
        (totalCanonicalLogReadout_measurable θ (x k)))))
  have hmean (k : ℕ) : (∫ p : Path (WPlus (n + 1)), f (p (t k))
      ∂(strictCanonicalPhysicalLaw θ (x k) : Measure (Path (WPlus (n + 1))))) =
        ∫ w, f (Y k w) ∂W := by
    let J (p : StrictLogPathSpace (n + 1)) := expReverseLogPath (strictLogPath p)
    let L (w : LogRowPath (n + 1)) := (totalCanonicalLogReadout θ (x k) w).val
    have hJ : Measurable J := (measurable_expReverseLogPath _).comp strictLogPath_measurable
    have hL : Measurable L := measurable_subtype_coe.comp
      (totalCanonicalLogReadout_measurable θ (x k))
    change (∫ p : Path (WPlus (n + 1)), f (p (t k))
      ∂(strictCanonicalPhysicalLaw θ (x k) : Measure (Path (WPlus (n + 1))))) = _
    rw [← totalCanonicalLogReadout_positive_law]
    exact integral_map (hJ.comp hL).aemeasurable
      (f.continuous.measurable.comp (ContinuousMap.measurable_eval (t k))).aestronglyMeasurable
  simp_rw [hmean]
  suffices h : Tendsto (fun k => ∫ w, f (Y k w) ∂W) atTop
      (𝓝 (∫ _ : LogRowPath (n + 1), (0 : ℝ) ∂W)) by
    simpa only [integral_zero] using h
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
  · exact fun k => (f.continuous.measurable.comp (hY k)).aestronglyMeasurable
  · exact integrable_const _
  · exact fun k => ae_of_all _ fun w => f.norm_coe_le_norm (Y k w)
  · filter_upwards [ae_all_iff.mpr (fun k => logWienerPathMeasure_ae_realizable θ (x k))] with w hw
    let g (s : Time) := Real.exp (w s (0 : Fin (n + 1)).rev + ((θ - 1) / 2) * (s : ℝ))
    have hg : Continuous g := Real.continuous_exp.comp
      (((continuous_apply (0 : Fin (n + 1)).rev).comp w.continuous).add
        (continuous_const.mul NNReal.continuous_coe))
    obtain ⟨c, hc, hcg⟩ := isCompact_Icc.exists_forall_le' (s := Icc (0 : Time) T)
      hg.continuousOn (a := (0 : ℝ)) (fun s _ => Real.exp_pos _)
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨R, hR⟩ := hf ε hε
    filter_upwards [hx.eventually (eventually_gt_atTop (R / c))] with k hk
    rw [dist_zero_right]
    apply hR
    have hm := strictPhysicalReadout_largest_lower θ (x k) w (hw k) (t k)
    have hc' := hcg (t k) ⟨by positivity, ht k⟩
    have hpos : 0 ≤ (expReverseRow (x k)).val.val 0 := (expReverseRow (x k)).val.property.2 0
    exact ((div_lt_iff₀ hc).mp hk).trans_le ((mul_le_mul_of_nonneg_left hc' hpos).trans hm)

/-- Compactly supported tests are a special case of the largest-coordinate
tail estimate. -/
theorem strictPhysicalTest_tendsto_zero_atInfinity (θ : ℝ) {n : ℕ}
    (x : ℕ → StrictY (n + 1)) (t : ℕ → Time) (T : Time) (ht : ∀ k, t k ≤ T)
    (hx : Tendsto (fun k => (expReverseRow (x k)).val.val 0) atTop atTop)
    (f : WPlus (n + 1) →ᵇ ℝ) (R : ℝ) (hf : ∀ y, R < y.val 0 → f y = 0) :
    Tendsto (fun k => ∫ p : Path (WPlus (n + 1)), f (p (t k))
      ∂(strictCanonicalPhysicalLaw θ (x k) : Measure (Path (WPlus (n + 1))))) atTop (𝓝 0) :=
  strictPhysicalTest_tendsto_zero_atInfinity_of_tail θ x t T ht hx f <| by
    intro ε hε
    exact ⟨R, fun y hy => by simpa only [hf y hy, norm_zero] using hε⟩

end GLNSpde
