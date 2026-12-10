module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianSchauderSmallBall
public import Mathlib.Probability.BrownianMotion.Basic

/-! Equality of the actual Brownian window law and the rescaled unit Schauder law. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal Function
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory

namespace InterlacingDiffusions.Stochastic

attribute [local instance] gaussianSequenceMeasure_probability

/-- Rescale a unit Schauder process to the given time interval. -/
def scaledGaussianSchauder (T r : ℝ≥0) (ω : GaussianSequenceSample) : ℝ :=
  Real.sqrt T * gaussianSchauderSeries ((r : ℝ) / T) ω

theorem measurable_scaledGaussianSchauder (T r : ℝ≥0) :
    Measurable (scaledGaussianSchauder T r) :=
  (measurable_gaussianSchauderSeries _).const_mul _

private theorem scaledGaussianSchauder_isGaussianProcess (T : ℝ≥0) :
    IsGaussianProcess (scaledGaussianSchauder T) gaussianSequenceMeasure :=
  (gaussianSchauderSeries_isGaussianProcess.comp_right (fun r : ℝ≥0 => (r : ℝ) / T)).smul
    (fun _ => Real.sqrt T)

private theorem scaledGaussianSchauder_covariance (T : ℝ≥0) (hT : 0 < T) {r s : ℝ≥0}
    (hr : r ≤ T) (hs : s ≤ T) :
    cov[scaledGaussianSchauder T r, scaledGaussianSchauder T s; gaussianSequenceMeasure] =
      (min r s : ℝ≥0) := by
  have hTR : 0 < (T : ℝ) := hT
  have hRatio (q : ℝ≥0) (hq : q ≤ T) : (q : ℝ) / T ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg q.coe_nonneg hTR.le, (div_le_one hTR).mpr hq⟩
  change cov[(fun ω => Real.sqrt T * gaussianSchauderSeries ((r : ℝ) / T) ω),
    (fun ω => Real.sqrt T * gaussianSchauderSeries ((s : ℝ) / T) ω); gaussianSequenceMeasure] = _
  rw [covariance_const_mul_left, covariance_const_mul_right,
    covariance_gaussianSchauderSeries_unit (hRatio r hr) (hRatio s hs)]
  by_cases hrs : r ≤ s
  · rw [min_eq_left hrs, min_eq_left (div_le_div_of_nonneg_right (show (r : ℝ) ≤ s from hrs) hTR.le)]
    calc
      _ = (Real.sqrt T)^2 * ((r : ℝ) / T) := by ring
      _ = _ := by rw [Real.sq_sqrt T.coe_nonneg]; field_simp
  · have hsr : s ≤ r := le_of_not_ge hrs
    rw [min_eq_right hsr, min_eq_right (div_le_div_of_nonneg_right (show (s : ℝ) ≤ r from hsr) hTR.le)]
    calc
      _ = (Real.sqrt T)^2 * ((s : ℝ) / T) := by ring
      _ = _ := by rw [Real.sq_sqrt T.coe_nonneg]; field_simp

private theorem scaledGaussianSchauder_hasLaw (T : ℝ≥0) (hT : 0 < T) (J : Finset ℝ≥0)
    (hJ : ∀ r ∈ J, r ≤ T) :
    HasLaw (fun ω (r : J) => scaledGaussianSchauder T r ω)
      (projectiveFamily J) gaussianSequenceMeasure := by
  let X := scaledGaussianSchauder T
  have hG : IsGaussianProcess X gaussianSequenceMeasure := scaledGaussianSchauder_isGaussianProcess T
  change HasLaw (fun ω => J.restrict (fun r => X r ω)) (projectiveFamily J) gaussianSequenceMeasure
  refine ⟨.of_eval fun r => (measurable_scaledGaussianSchauder T (r : ℝ≥0)).aemeasurable, ?_⟩
  apply (MeasurableEquiv.toLp 2 (J → ℝ)).map_measurableEquiv_injective
  rw [MeasurableEquiv.coe_toLp, ← PiLp.coe_symm_continuousLinearEquiv 2 ℝ]
  have := (hG.hasGaussianLaw J).isGaussian_map
  apply IsGaussian.ext
  · rw [integral_map, integral_map, integral_map]
    · simp only [id_eq]
      rw [ContinuousLinearEquiv.integral_comp_id_comm, ContinuousLinearEquiv.integral_comp_comm]
      simp only [PiLp.continuousLinearEquiv_symm_apply, integral_id_projectiveFamily,
        WithLp.toLp_zero, WithLp.toLp_eq_zero]
      congr with i
      rw [eval_integral]
      · change (∫ ω, Real.sqrt T * gaussianSchauderSeries ((i.val : ℝ) / T) ω
          ∂gaussianSequenceMeasure) = 0
        rw [integral_const_mul, integral_gaussianSchauderSeries, mul_zero]
      · exact fun i => (hG.hasGaussianLaw_eval (i : ℝ≥0)).integrable
    any_goals fun_prop
    exact .of_eval fun _ => hG.aemeasurable _
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_of_isSymm isPosSemidef_covarianceBilin.isSymm
      isPosSemidef_covarianceBilin.isSymm fun x => ?_
    simp only [ContinuousLinearMap.toBilinForm_apply]
    rw [PiLp.coe_symm_continuousLinearEquiv, covarianceBilin_apply_pi, covarianceBilin_apply_pi]
    · congrm ∑ i, ∑ j, _ * ?_
      rw [covariance_eval_projectiveFamily, covariance_map]
      · exact scaledGaussianSchauder_covariance T hT (hJ _ i.property) (hJ _ j.property)
      any_goals exact Measurable.aestronglyMeasurable (by fun_prop)
      exact .of_eval fun _ => hG.aemeasurable _
    · exact fun i => (IsGaussian.hasGaussianLaw_id.eval i).memLp_two
    · exact fun i => ((hG.hasGaussianLaw J).isGaussian_map.hasGaussianLaw_id.eval i).memLp_two

/-- The raw time-window law agrees with a rescaled unit Schauder law; the
clipping convention simply holds the terminal value after the window. -/
theorem brownianWindow_eq_scaledGaussianSchauder
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (hBm : ∀ r, Measurable (B r)) (T : ℝ≥0) (hT : 0 < T) :
    Measure.map (fun ω r => B (min r T) ω) P =
      Measure.map (fun ω r => scaledGaussianSchauder T (min r T) ω) gaussianSequenceMeasure := by
  let Y := fun ω r => B (min r T) ω
  let X := fun ω r => scaledGaussianSchauder T (min r T) ω
  let F (J : Finset ℝ≥0) := Measure.map (fun ω (i : J) => Y ω i) P
  let : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  let (J : Finset ℝ≥0) : IsFiniteMeasure (F J) :=
    inferInstanceAs (IsFiniteMeasure (Measure.map (fun ω (i : J) => Y ω i) P))
  have hY : Measurable Y := Measurable.of_eval fun r => hBm (min r T)
  have hX : Measurable X := Measurable.of_eval fun r => measurable_scaledGaussianSchauder T _
  have hR (J : Finset ℝ≥0) : Measurable (J.restrict : (ℝ≥0 → ℝ) → J → ℝ) :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  have hYP : IsProjectiveLimit (Measure.map Y P) F := fun J =>
    Measure.map_map (hR J) hY
  have hXP : IsProjectiveLimit (Measure.map X gaussianSequenceMeasure) F := by
    intro J
    rw [Measure.map_map (hR J) hX]
    let K := J.image (fun r => min r T)
    have hK (r : ℝ≥0) (hr : r ∈ K) : r ≤ T := by
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hr
      exact min_le_right q T
    let obs (w : K → ℝ) (i : J) := w ⟨min i.val T, Finset.mem_image_of_mem _ i.property⟩
    have hObs : Measurable obs := Measurable.of_eval fun _ => measurable_pi_apply _
    change Measure.map (obs ∘ (fun ω (i : K) => scaledGaussianSchauder T i ω)) gaussianSequenceMeasure =
      Measure.map (obs ∘ (fun ω (i : K) => B i ω)) P
    rw [← Measure.map_map hObs (Measurable.of_eval fun i => measurable_scaledGaussianSchauder T i.val),
      ← Measure.map_map hObs (Measurable.of_eval fun i => hBm i.val)]
    rw [(scaledGaussianSchauder_hasLaw T hT K hK).map_eq]
    exact congrArg (Measure.map obs) (hB.hasLaw K).map_eq.symm
  exact hYP.unique hXP

end InterlacingDiffusions.Stochastic
