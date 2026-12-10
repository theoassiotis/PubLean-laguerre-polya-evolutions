import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.ThickenedIndicator

/-! Recover a density on an open chamber by testing with continuous functions
that vanish off the chamber. The resulting density is real and nonnegative
almost everywhere before it is converted to `ENNReal.ofReal`. -/

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace ISDE.Finite

private noncomputable def cutoffRadius (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)

private theorem cutoffRadius_pos (n : ℕ) : 0 < cutoffRadius n := by
  unfold cutoffRadius
  positivity

private noncomputable def openCutoff {E : Type*} [PseudoMetricSpace E]
    (U : Set E) (n : ℕ) (x : E) : ℝ :=
  1 - (thickenedIndicator (cutoffRadius_pos n) Uᶜ x : ℝ)

private theorem continuous_openCutoff {E : Type*} [PseudoMetricSpace E]
    (U : Set E) (n : ℕ) : Continuous (openCutoff U n) :=
  continuous_const.sub (continuous_subtype_val.comp (thickenedIndicator (cutoffRadius_pos n) Uᶜ).continuous)

private theorem norm_openCutoff_le_one {E : Type*} [PseudoMetricSpace E]
    (U : Set E) (n : ℕ) (x : E) : ‖openCutoff U n x‖ ≤ 1 := by
  have h : (thickenedIndicator (cutoffRadius_pos n) Uᶜ x : ℝ) ≤ 1 := by
    exact_mod_cast thickenedIndicator_le_one (cutoffRadius_pos n) Uᶜ x
  rw [openCutoff, Real.norm_of_nonneg (sub_nonneg.mpr h)]
  exact sub_le_self _ (by positivity)

private theorem openCutoff_zero {E : Type*} [PseudoMetricSpace E] {U : Set E}
    (n : ℕ) {x : E} (hx : x ∉ U) : openCutoff U n x = 0 := by
  rw [openCutoff, thickenedIndicator_one (cutoffRadius_pos n) Uᶜ hx]
  norm_num

private theorem tendsto_openCutoff {E : Type*} [PseudoMetricSpace E] {U : Set E}
    (hU : IsOpen U) {x : E} (hx : x ∈ U) : Tendsto (fun n => openCutoff U n x) atTop (𝓝 1) := by
  have ht : Tendsto cutoffRadius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h := tendsto_pi_nhds.mp (thickenedIndicator_tendsto_indicator_closure cutoffRadius_pos ht Uᶜ) x
  rw [hU.isClosed_compl.closure_eq, indicator_of_notMem (show x ∉ Uᶜ from fun h => h hx)] at h
  have hval : Tendsto (fun n => (thickenedIndicator (cutoffRadius_pos n) Uᶜ x : ℝ))
      atTop (𝓝 0) := by
    have h' := (continuous_subtype_val.tendsto (0:ℝ≥0)).comp h
    change Tendsto (fun n => (thickenedIndicator (cutoffRadius_pos n) Uᶜ x : ℝ))
      atTop (𝓝 ((0:ℝ≥0) : ℝ)) at h'
    simpa only [NNReal.coe_zero] using h'
  have h1 : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  simpa only [openCutoff, sub_zero] using h1.sub hval

private theorem integrable_posPart {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {p : E → ℝ} (hp : Integrable p μ) : Integrable (fun x => max (p x) 0) μ := by
  apply hp.norm.mono' ((hp.aemeasurable.max aemeasurable_const).aestronglyMeasurable)
  filter_upwards with x
  change ‖max (p x) 0‖ ≤ ‖p x‖
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le (le_abs_self _) (norm_nonneg _)

private theorem isFiniteMeasure_withDensity_posPart {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {p : E → ℝ} (hp : Integrable p μ) :
    IsFiniteMeasure (μ.withDensity (fun x => ENNReal.ofReal (p x))) := by
  have hI := integrable_posPart hp
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have he (x : E) : ENNReal.ofReal (p x) = ENNReal.ofReal (max (p x) 0) := by
    rw [← ENNReal.toReal_ofReal', ENNReal.ofReal_toReal ENNReal.ofReal_ne_top]
  simp_rw [he]
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _ => le_max_right _ _)]
  exact ENNReal.ofReal_lt_top

set_option maxHeartbeats 1500000 in
/-- A finite law supported on `U` with the stated integrals on bounded
continuous tests vanishing outside `U` has the indicated ordinary density.
The ambient reference measure can be any measure on the Borel space. -/
theorem nonneg_and_eq_withDensity_restrict_of_tests {E : Type*} [MetricSpace E]
    [LocallyCompactSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (μ m : Measure E) [IsFiniteMeasure μ] {U : Set E} (hU : IsOpen U) (hμU : ∀ᵐ x ∂μ, x ∈ U)
    (p : E → ℝ) (hp : Measurable p) (hpi : IntegrableOn p U m)
    (htest : ∀ g : E → ℝ, Continuous g → (∃ C, ∀ x, ‖g x‖ ≤ C) → (∀ x ∉ U, g x = 0) →
      (∫ x, g x ∂μ) = ∫ x in U, p x * g x ∂m) :
    (∀ᵐ x ∂m.restrict U, 0 ≤ p x) ∧
      μ = (m.restrict U).withDensity (fun x => ENNReal.ofReal (p x)) := by
  let ν := m.restrict U
  let ρpos := ν.withDensity (fun x => ENNReal.ofReal (p x))
  let ρneg := ν.withDensity (fun x => ENNReal.ofReal (-p x))
  haveI : IsFiniteMeasure ρpos := isFiniteMeasure_withDensity_posPart hpi
  haveI : IsFiniteMeasure ρneg := isFiniteMeasure_withDensity_posPart hpi.neg
  have hext (g : E → ℝ) (hg : Continuous g) (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) :
      (∫ x, g x ∂μ) = ∫ x, p x * g x ∂ν := by
    let G (n : ℕ) (x : E) := openCutoff U n x * g x
    have hGcont (n : ℕ) : Continuous (G n) := (continuous_openCutoff U n).mul hg
    have hGb (n : ℕ) (x : E) : ‖G n x‖ ≤ C := by
      change ‖openCutoff U n x * g x‖ ≤ C
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (norm_openCutoff_le_one U n x) (norm_nonneg _)).trans
        (by simpa only [one_mul] using hC x)
    have hG (n : ℕ) : (∫ x, G n x ∂μ) = ∫ x, p x * G n x ∂ν :=
      htest (G n) (hGcont n) ⟨C, hGb n⟩ (fun x hx => by simp [G, openCutoff_zero n hx])
    have ht (x : E) (hx : x ∈ U) : Tendsto (fun n => G n x) atTop (𝓝 (g x)) := by
      simpa only [one_mul] using (tendsto_openCutoff hU hx).mul_const (g x)
    have hl : Tendsto (fun n => ∫ x, G n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun _ => C) (fun n => (hGcont n).aestronglyMeasurable)
        (integrable_const C) (fun n => Eventually.of_forall (hGb n)) (hμU.mono ht)
    have hr : Tendsto (fun n => ∫ x, p x * G n x ∂ν) atTop (𝓝 (∫ x, p x * g x ∂ν)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => ‖p x‖*C)
        (fun n => hp.aestronglyMeasurable.mul (hGcont n).aestronglyMeasurable) (hpi.norm.mul_const C)
        (fun n => Eventually.of_forall fun x => ?_) ?_
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hGb n x) (norm_nonneg _)
      · filter_upwards [ae_restrict_mem (μ := m) hU.measurableSet] with x hx
        exact (ht x hx).const_mul (p x)
    exact tendsto_nhds_unique hl (hr.congr fun n => (hG n).symm)
  have hmeas : μ + ρneg = ρpos := by
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro g
    obtain ⟨C,hC⟩ := g.continuous.bounded_above_of_compact_support g.hasCompactSupport
    have hI (ξ : Measure E) [IsFiniteMeasure ξ] : Integrable (g : E → ℝ) ξ :=
      (integrable_const C).mono' g.continuous.aestronglyMeasurable (Eventually.of_forall hC)
    have hInt (q : E → ℝ) (hq : Measurable q) :
        (∫ x, g x ∂ν.withDensity (fun x => ENNReal.ofReal (q x))) = ∫ x, max (q x) 0 * g x ∂ν := by
      rw [integral_withDensity_eq_integral_toReal_smul hq.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      simp only [ENNReal.toReal_ofReal', smul_eq_mul]
    rw [integral_add_measure (hI μ) (hI ρneg), hext g g.continuous C hC]
    change (∫ x, p x * g x ∂ν) + (∫ x, g x ∂ρneg) = ∫ x, g x ∂ρpos
    rw [show (∫ x, g x ∂ρneg) = ∫ x, max (-p x) 0 * g x ∂ν from hInt _ hp.neg,
      show (∫ x, g x ∂ρpos) = ∫ x, max (p x) 0 * g x ∂ν from hInt _ hp,
      ← integral_add]
    · apply integral_congr_ae
      filter_upwards with x
      change p x*g x + max (-p x) 0*g x = max (p x) 0*g x
      rcases le_total 0 (p x) with h | h
      · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
        ring
    · exact hpi.mul_bdd g.continuous.aestronglyMeasurable (Eventually.of_forall hC)
    · exact (integrable_posPart hpi.neg).mul_bdd g.continuous.aestronglyMeasurable
        (Eventually.of_forall hC)
  let A := {x | p x < 0}
  have hA : MeasurableSet A := measurableSet_lt hp measurable_const
  have hposA : ρpos A = 0 := by
    dsimp only [ρpos]
    rw [withDensity_apply _ hA]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_restrict_mem (μ := ν) hA] with x hx
    exact ENNReal.ofReal_eq_zero.mpr (le_of_lt hx)
  have hnegAc : ρneg Aᶜ = 0 := by
    dsimp only [ρneg]
    rw [withDensity_apply _ hA.compl]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_restrict_mem (μ := ν) hA.compl] with x hx
    exact ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr (not_lt.mp hx))
  have hnegA : ρneg A = 0 := by
    have h := congrArg (fun ξ : Measure E => ξ A) hmeas
    rw [Measure.add_apply, hposA] at h
    exact (add_eq_zero.mp h).2
  have hzero : ρneg = 0 := by
    apply Measure.measure_univ_eq_zero.mp
    rw [← measure_add_measure_compl hA, hnegA, hnegAc, add_zero]
  have hnon := (withDensity_eq_zero_iff hp.neg.ennreal_ofReal.aemeasurable).mp hzero
  refine ⟨hnon.mono fun _ h => neg_nonpos.mp (ENNReal.ofReal_eq_zero.mp h), ?_⟩
  rwa [hzero, add_zero] at hmeas

end ISDE.Finite
