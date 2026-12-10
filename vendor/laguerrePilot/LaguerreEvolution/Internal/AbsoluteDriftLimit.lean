module

public import LaguerreEvolution.Internal.AbsoluteSignCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-! Actual L¹ drift limits: no expectation or uniformly separated path is assumed. -/

public section

open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology

namespace LaguerreGeneral.Internal

lemma integrable_sign_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (z a : α → ℝ) (hz : Measurable z) (ha : Integrable a μ) :
    Integrable (fun x => Real.sign (z x) * a x) μ := by
  exact ha.bdd_mul (real_sign_measurable.comp hz).aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using real_sign_abs_le_one (z x))

lemma integrable_dyadicSlope_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (n : ℕ) (z a : α → ℝ) (hz : Measurable z) (ha : Integrable a μ) :
    Integrable (fun x => dyadicAbsoluteSlope n (z x) * a x) μ := by
  exact ha.bdd_mul ((dyadicAbsoluteSlope_continuous n).measurable.comp hz).aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using dyadicAbsoluteSlope_abs_le_one n (z x))

lemma tendsto_integral_dyadicSlope_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (z a : α → ℝ) (hz : Measurable z) (ha : Integrable a μ) :
    Tendsto (fun n => ∫ x, dyadicAbsoluteSlope n (z x) * a x ∂μ) atTop
      (𝓝 (∫ x, Real.sign (z x) * a x ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => ‖a x‖)
    (fun n => (integrable_dyadicSlope_mul n z a hz ha).aestronglyMeasurable) ha.norm
  · intro n
    exact Eventually.of_forall fun x => by
      rw [norm_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (show ‖dyadicAbsoluteSlope n (z x)‖ ≤ 1 by
          simpa only [Real.norm_eq_abs] using dyadicAbsoluteSlope_abs_le_one n (z x)) (norm_nonneg _)
  · exact Eventually.of_forall fun x => (tendsto_dyadicAbsoluteSlope (z x)).mul_const (a x)

lemma tendsto_integral_norm_dyadicSlope_error {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (z a : α → ℝ) (hz : Measurable z) (ha : Integrable a μ) :
    Tendsto (fun n => ∫ x, ‖(dyadicAbsoluteSlope n (z x) - Real.sign (z x)) * a x‖ ∂μ)
      atTop (𝓝 0) := by
  have hi (n) := ((integrable_dyadicSlope_mul n z a hz ha).sub (integrable_sign_mul z a hz ha)).norm
  have hlim := tendsto_integral_of_dominated_convergence (fun x => 2 * ‖a x‖)
    (F := fun n x => ‖(dyadicAbsoluteSlope n (z x) - Real.sign (z x)) * a x‖)
    (f := fun _ => (0 : ℝ)) (fun n => by simpa only [Pi.sub_apply, sub_mul] using (hi n).aestronglyMeasurable)
    (ha.norm.const_mul 2) (fun n => Eventually.of_forall fun x => by
      rw [norm_norm, norm_mul]
      have hb : ‖dyadicAbsoluteSlope n (z x) - Real.sign (z x)‖ ≤ 2 := by
        apply (norm_sub_le _ _).trans
        have h1 := dyadicAbsoluteSlope_abs_le_one n (z x)
        have h2 := real_sign_abs_le_one (z x)
        simpa only [Real.norm_eq_abs, one_add_one_eq_two] using add_le_add h1 h2
      exact mul_le_mul_of_nonneg_right hb (norm_nonneg _))
    (Eventually.of_forall fun x => by
      simpa only [sub_self, zero_mul, norm_zero] using
        (((tendsto_dyadicAbsoluteSlope (z x)).sub_const (Real.sign (z x))).mul_const (a x)).norm)
  simpa only [integral_zero] using hlim

lemma sign_drift_intervalIntegrable (z a : ℝ≥0 → ℝ) (hz : Continuous z)
    (ha : ∀ s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal) volume s t) :
    ∀ s t, IntervalIntegrable (fun r : ℝ => Real.sign (z r.toNNReal) * a r.toNNReal) volume s t := by
  intro s t
  exact ⟨integrable_sign_mul _ _ ((hz.comp continuous_real_toNNReal).measurable) (ha s t).1,
    integrable_sign_mul _ _ ((hz.comp continuous_real_toNNReal).measurable) (ha s t).2⟩

lemma tendsto_dyadicSlope_drift_integral (z a : ℝ≥0 → ℝ) (hz : Continuous z)
    (ha : ∀ s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal) volume s t) (T : ℝ≥0) :
    Tendsto (fun n => ∫ r in Ioc (0 : ℝ) (T : ℝ), dyadicAbsoluteSlope n (z r.toNNReal) * a r.toNNReal)
      atTop (𝓝 (∫ r in Ioc (0 : ℝ) (T : ℝ), Real.sign (z r.toNNReal) * a r.toNNReal)) := by
  exact tendsto_integral_dyadicSlope_mul _ _ ((hz.comp continuous_real_toNNReal).measurable)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp (ha 0 T))

end LaguerreGeneral.Internal
