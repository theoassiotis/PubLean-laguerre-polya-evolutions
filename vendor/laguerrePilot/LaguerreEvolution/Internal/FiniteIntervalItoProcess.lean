module

public import LaguerreEvolution.Internal.ItoL2Process
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic

/-! Arbitrary finite interval Itô processes and their actual uniform L¹ bound. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace LaguerreGeneral.Internal

noncomputable def finiteIntervalItoProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (B : ℝ≥0 → Ω → ℝ) (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) :
    (PredictableInterval ℱ P →₀ ℝ) →ₗ[ℝ] (ℝ≥0 → Ω → ℝ) :=
  Finsupp.linearCombination ℝ (fun q => brownianIntervalIntegral B q.start q.stop q.coefficient)

lemma finiteIntervalItoProcess_apply {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (B : ℝ≥0 → Ω → ℝ) (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (x : PredictableInterval ℱ P →₀ ℝ) (t : ℝ≥0) :
    finiteIntervalItoProcess B ℱ P x t =
      Finsupp.linearCombination ℝ
        (fun q => brownianIntervalIntegral B q.start q.stop q.coefficient t) x := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero, Pi.zero_apply]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | single q c => simp only [finiteIntervalItoProcess, Finsupp.linearCombination_single, Pi.smul_apply]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {B : ℝ≥0 → Ω → ℝ}
variable (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBadp : StronglyAdapted ℱ B)
variable (hind : ∀ s t, s ≤ t →
  Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)

include hB hBadp hind in
lemma finiteIntervalItoProcess_martingale (x : PredictableInterval ℱ P →₀ ℝ) :
    Martingale (finiteIntervalItoProcess B ℱ P x) ℱ P := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]; exact martingale_zero ℝ ℱ P
  | add x y hx hy => simpa only [map_add] using hx.add hy
  | single q c =>
    simp only [finiteIntervalItoProcess, Finsupp.linearCombination_single]
    exact (brownianIntervalIntegral_martingale hB ℱ hBadp q.start q.stop q.ordered
      q.coefficient q.measurable q.squareIntegrable hind).smul c

lemma finiteIntervalItoProcess_ae_eq_value (x : PredictableInterval ℱ P →₀ ℝ) (t : ℝ≥0) :
    finiteIntervalItoProcess B ℱ P x t =ᵐ[P]
      itoL2Value hB ℱ hBadp hind t (intervalInputInClosure ℱ P x) := by
  rw [finiteIntervalItoProcess_apply]
  exact (itoL2Value_on_finite_coeFn hB ℱ hBadp hind t x).symm

omit hB hBadp hind [IsProbabilityMeasure P] in
lemma finiteIntervalItoProcess_continuous_paths (hBc : IsBrownianReal B P)
    (x : PredictableInterval ℱ P →₀ ℝ) :
    ∀ᵐ ω ∂P, Continuous (fun t => finiteIntervalItoProcess B ℱ P x t ω) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero, Pi.zero_apply]; exact Filter.Eventually.of_forall fun _ => continuous_const
  | add x y hx hy =>
    filter_upwards [hx, hy] with ω hxω hyω
    simpa only [map_add, Pi.add_apply, Pi.add_def] using hxω.add hyω
  | single q c =>
    filter_upwards [brownianIntervalIntegral_continuous_paths hBc q.start q.stop q.coefficient] with ω hω
    simpa only [finiteIntervalItoProcess, Finsupp.linearCombination_single, Pi.smul_apply, smul_eq_mul, Pi.mul_def]
      using continuous_const.mul hω

lemma realL2_integral_norm_le (f : Ω →₂[P] ℝ) : (∫ ω, ‖f ω‖ ∂P) ≤ ‖f‖ := by
  rw [integral_norm_eq_lintegral_enorm (Lp.memLp f).aestronglyMeasurable,
    ← eLpNorm_one_eq_lintegral_enorm (Lp.memLp f).aestronglyMeasurable, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2))

include hB hBadp hind in
lemma finiteIntervalItoProcess_integral_norm_le (x : PredictableInterval ℱ P →₀ ℝ) (t : ℝ≥0) :
    (∫ ω, ‖finiteIntervalItoProcess B ℱ P x t ω‖ ∂P) ≤ ‖intervalInputInClosure ℱ P x‖ := by
  calc
    _ = ∫ ω, ‖itoL2Value hB ℱ hBadp hind t (intervalInputInClosure ℱ P x) ω‖ ∂P :=
      integral_congr_ae (by
        filter_upwards [finiteIntervalItoProcess_ae_eq_value hB ℱ hBadp hind x t] with ω hω
        exact congrArg norm hω)
    _ ≤ ‖itoL2Value hB ℱ hBadp hind t (intervalInputInClosure ℱ P x)‖ := realL2_integral_norm_le _
    _ ≤ _ := itoL2Value_norm_le hB ℱ hBadp hind t _

omit hB hBadp hind [IsProbabilityMeasure P] in
lemma realMartingale_norm_submartingale (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M ℱ P) :
    Submartingale (fun t ω => ‖M t ω‖) ℱ P := by
  refine ⟨fun t => (hM.stronglyMeasurable t).norm, ?_, fun t => (hM.integrable t).norm⟩
  intro s t hst
  filter_upwards [norm_condExp_le (μ := P) (m := ℱ s) (M t), hM.condExp_ae_eq hst] with ω hnorm hce
  simpa only [hce] using hnorm

end LaguerreGeneral.Internal
