module

public import GLNSpde.Boundary.PositiveOrbitalContinuity
public import GLNSpde.Entire.PositiveCompact
import OrbitalBeta.Boundary.FiniteClassificationMeasurable
import OrbitalBeta.Foundations.DiagonalMoments

/-! The first positive orbital coordinate detects escape of the enhanced mass. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal BigOperators

namespace GLNSpde
open Draft OrbitalBeta OrbitalBeta.Draft OrbitalBeta.Foundations

theorem glPositiveOrbital_firstLaw (v : UpsilonPlus) :
    (glPositiveOrbitalBoundaryLink 0 v).map (fun x => x.val 0) =
      finiteDiagonalLaw glOrbitalTheta (positiveOrbitalParameter v) := by
  have hs := congrArg (fun μ : Measure (Row 1) => μ.map (fun a => a.val 0))
    (glPositiveOrbitalBoundaryLink_map_signed v 0)
  have hm : Measurable (fun a : Row 1 => a.val 0) := (measurable_pi_apply 0).comp measurable_subtype_coe
  rw [Measure.map_map hm continuous_glOrbitalRow.measurable] at hs
  refine hs.trans ?_
  rw [glSignedOrbitalBoundaryLink_apply]
  change (Measure.map (fun a : Array => a 0)
    (glOrbitalBoundary.pure (positiveOrbitalParameter v) : Measure Array)).map (fun a : Row 1 => a.val 0) = _
  rw [Measure.map_map hm (measurable_pi_apply 0)]
  have h := (glOrbitalBoundary.classification.2.2.2.2 (positiveOrbitalParameter v)).2.2 0
  convert h using 2
  funext a
  change (a 0).val 0 = ∑ j : Fin 1, (a 0).val j
  rw [Fin.sum_univ_one]

theorem positiveOrbitalParameter_delta_le_mass_sq (v : UpsilonPlus) :
    (positiveOrbitalParameter v).delta ≤ v.val.2 ^ 2 := by
  have hm : 0 ≤ v.val.2 := (tsum_nonneg v.property.1.2).trans v.property.2.2
  rw [positiveOrbitalParameter_delta]
  calc
    _ ≤ ∑' i, v.val.2 * v.val.1 i := (positiveState_square_summable v).tsum_le_tsum (fun i => by
      rw [pow_two, mul_comm (v.val.2)]
      exact mul_le_mul_of_nonneg_left ((v.property.2.1.le_tsum i
        (fun j _ => v.property.1.2 j)).trans v.property.2.2) (v.property.1.2 i))
      (v.property.2.1.mul_left _)
    _ ≤ _ := by
      rw [tsum_mul_left, pow_two]
      exact mul_le_mul_of_nonneg_left v.property.2.2 hm

private theorem scalar_tail_of_two_moments (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {m : ℝ} (hm : 0 < m) (h₁ : Integrable (fun x : ℝ => x) μ) (h₂ : Integrable (fun x : ℝ => x ^ 2) μ)
    (hmean : (∫ x : ℝ, x ∂μ) = m) (hsq : (∫ x : ℝ, x ^ 2 ∂μ) ≤ 2 * m ^ 2) :
    1 / 16 ≤ μ.real (Ioi (m / 4)) := by
  let S := Ioi (m / 4)
  have hS : MeasurableSet S := measurableSet_Ioi
  have hpoint (x : ℝ) : x ≤ m / 4 + S.indicator (fun _ => 8 * m) x + x ^ 2 / (8 * m) := by
    have hnn : 0 ≤ x ^ 2 / (8 * m) := by positivity
    by_cases h : x ∈ S
    · rw [indicator_of_mem h]
      by_cases hx : x ≤ 8 * m
      · linarith
      · have h : x ≤ x ^ 2 / (8 * m) := by
          apply (le_div_iff₀ (by positivity : 0 < 8 * m)).mpr
          rw [pow_two]
          exact mul_le_mul_of_nonneg_left (le_of_not_ge hx) (by linarith)
        linarith
    · rw [indicator_of_notMem h]
      exact (le_of_not_gt h).trans (by linarith)
  have hi : Integrable (S.indicator (fun _ : ℝ => 8 * m)) μ := (integrable_const _).indicator hS
  have hj : Integrable (fun x : ℝ => x ^ 2 / (8 * m)) μ := h₂.div_const _
  have h := integral_mono h₁ (((integrable_const (m / 4)).add hi).add hj) hpoint
  change (∫ x : ℝ, x ∂μ) ≤ ∫ x : ℝ, (m / 4 + S.indicator (fun _ => 8 * m) x) + x ^ 2 / (8 * m) ∂μ at h
  have k₁ := integral_add (f := fun x : ℝ => m / 4 + S.indicator (fun _ => 8 * m) x)
    ((integrable_const (m / 4)).add hi) hj
  have k₂ := integral_add (f := fun _ : ℝ => m / 4) (integrable_const _) hi
  rw [k₁, k₂,
    integral_indicator_const (8 * m) hS, integral_div (8 * m) (fun x : ℝ => x ^ 2),
    integral_const, hmean] at h
  have hsq' : (∫ x : ℝ, x ^ 2 ∂μ) / (8 * m) ≤ m / 4 := by
    apply (div_le_iff₀ (by positivity : 0 < 8 * m)).mpr
    nlinarith only [hsq]
  have huniv : μ.real univ = 1 := by simp [measureReal_def]
  rw [huniv] at h
  simp only [one_smul, smul_eq_mul] at h
  by_contra! hn
  change μ.real S < 1 / 16 at hn
  nlinarith [mul_lt_mul_of_pos_left hn (show 0 < 8 * m by positivity)]

/-- A positive fixed proportion of the first orbital projection lies above
one quarter of the enhanced mass. This works also for pure excess mass. -/
theorem glPositiveOrbital_first_tail (v : UpsilonPlus) (hv : 0 < v.val.2) :
    1 / 16 ≤ (glPositiveOrbitalBoundaryLink 0 v).real {x | v.val.2 / 4 < x.val 0} := by
  let ω := positiveOrbitalParameter v
  let γ := v.val.2
  have hL := memLp_two_id_finiteDiagonalLaw glOrbitalTheta ω
  have h₁ : Integrable (fun x : ℝ => x) (finiteDiagonalLaw glOrbitalTheta ω) :=
    hL.integrable (by norm_num)
  have h₂ : Integrable (fun x : ℝ => x ^ 2) (finiteDiagonalLaw glOrbitalTheta ω) := by
    simpa only [id_eq, Real.norm_eq_abs, sq_abs] using (hL.integrable_norm_pow (by norm_num))
  have hsq := integral_sq_finiteDiagonalLaw glOrbitalTheta ω
  have hsq' : (∫ x : ℝ, x ^ 2 ∂finiteDiagonalLaw glOrbitalTheta ω) ≤ 2 * γ ^ 2 := by
    rw [hsq]
    change γ ^ 2 + ω.delta / 1 ≤ 2 * γ ^ 2
    rw [div_one]
    linarith [positiveOrbitalParameter_delta_le_mass_sq v]
  have h := scalar_tail_of_two_moments (finiteDiagonalLaw glOrbitalTheta ω) hv h₁ h₂
    (integral_id_finiteDiagonalLaw glOrbitalTheta ω) hsq'
  rw [← glPositiveOrbital_firstLaw] at h
  have hm : Measurable (fun a : WPlus 1 => a.val 0) := (measurable_pi_apply 0).comp measurable_subtype_coe
  rw [measureReal_def, Measure.map_apply hm measurableSet_Ioi] at h
  exact h

/-- A boundary probability's enhanced mass tail is controlled by the first
finite projection, uniformly over arbitrary mixtures of positive states. -/
theorem glPositiveOrbital_measure_tail (μ : ProbabilityMeasure UpsilonPlus) {R : ℝ} (hR : 0 ≤ R) :
    (16 : ℝ≥0∞)⁻¹ * (μ : Measure UpsilonPlus) {v | 4 * R < v.val.2} ≤
      (glPositiveOrbitalBoundaryLink 0 ∘ₘ (μ : Measure UpsilonPlus)) {x | R < x.val 0} := by
  let S : Set UpsilonPlus := {v | 4 * R < v.val.2}
  let U : Set (WPlus 1) := {x | R < x.val 0}
  have hS : MeasurableSet S := (isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)).measurableSet
  have hU : MeasurableSet U := (isOpen_lt continuous_const ((continuous_apply 0).comp continuous_subtype_val)).measurableSet
  rw [Measure.bind_apply hU (glPositiveOrbitalBoundaryLink 0).aemeasurable, ← lintegral_indicator_const hS]
  apply lintegral_mono
  intro v
  by_cases hv : v ∈ S
  · rw [indicator_of_mem hv]
    change 4 * R < v.val.2 at hv
    refine le_trans ?_ (measure_mono (show {x : WPlus 1 | v.val.2 / 4 < x.val 0} ⊆ U from
      fun x hx => (show R < v.val.2 / 4 by linarith).trans hx))
    have ht := glPositiveOrbital_first_tail v (by linarith)
    have h := ENNReal.ofReal_mono ht
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
    simpa using h
  · simp [indicator_of_notMem hv]

end GLNSpde
