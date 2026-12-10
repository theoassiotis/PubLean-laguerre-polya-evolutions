module

public import InterlacingDiffusions.Reflection.RegulatorSign
public import Mathlib.Basic.Real.Sign
import Mathlib.Tactic

/-! The literal discontinuous sign test in the regulator term of Proposition
5.2, pp52--53, arXiv:1607.07182v3. This is a deterministic boundary-integral
inequality, not a Tanaka formula or a stochastic uniqueness theorem. -/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped NNReal

namespace InterlacingDiffusions.Reflection

theorem measurable_real_sign : Measurable Real.sign := by
  unfold Real.sign
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const measurable_const)

theorem real_sign_nonpos {u : ℝ} (hu : u ≤ 0) : Real.sign u ≤ 0 := by
  rcases lt_or_eq_of_le hu with h | rfl
  · simp [Real.sign_of_neg h]
  · simp

theorem real_sign_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ Real.sign u := by
  rcases eq_or_lt_of_le hu with h | h
  · rw [← h]; simp
  · simp [Real.sign_of_pos h]

theorem norm_real_sign_le_one (u : ℝ) : ‖Real.sign u‖ ≤ 1 := by
  rcases Real.sign_apply_eq u with h | h | h <;> simp [h]

theorem TwoWallSolution.integrableOn_sign_gap {z z' l r : C(ℝ≥0, ℝ)}
    (S : TwoWallSolution z l r) (T : TwoWallSolution z' l r)
    (a b : ℝ≥0) (k : StieltjesFunction ℝ≥0) :
    IntegrableOn (fun t => Real.sign (S.path t - T.path t)) (Icc a b) k.measure := by
  have hm : Measurable (fun t => Real.sign (S.path t - T.path t)) :=
    measurable_real_sign.comp (S.path.continuous.sub T.path.continuous).measurable
  have hi : IntegrableOn (fun _ : ℝ≥0 => (1 : ℝ)) (Icc a b) k.measure :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  exact hi.mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun t => norm_real_sign_le_one _))

/-- The actual signed regulator contribution in the Tanaka comparison is
nonpositive. All four integrals are independently proved integrable above. -/
theorem TwoWallSolution.tanaka_regulator_sign_on_Icc {z z' l r : C(ℝ≥0, ℝ)}
    (S : TwoWallSolution z l r) (T : TwoWallSolution z' l r) (a b : ℝ≥0) :
    (∫ t in Icc a b, Real.sign (S.path t - T.path t) ∂S.lowerPush.measure) -
      (∫ t in Icc a b, Real.sign (S.path t - T.path t) ∂S.upperPush.measure) -
      (∫ t in Icc a b, Real.sign (S.path t - T.path t) ∂T.lowerPush.measure) +
      (∫ t in Icc a b, Real.sign (S.path t - T.path t) ∂T.upperPush.measure) ≤ 0 := by
  have hSL : (∫ t in Icc a b, Real.sign (S.path t - T.path t) ∂S.lowerPush.measure) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_of_ae S.ae_lower_contact] with t ht
    apply real_sign_nonpos
    rw [ht]
    exact sub_nonpos.mpr (T.lower_bound t)
  have hSU : 0 ≤ (∫ t in Icc a b, Real.sign (S.path t - T.path t) ∂S.upperPush.measure) := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_of_ae S.ae_upper_contact] with t ht
    apply real_sign_nonneg
    rw [ht]
    exact sub_nonneg.mpr (T.upper_bound t)
  have hTL : 0 ≤ (∫ t in Icc a b, Real.sign (S.path t - T.path t) ∂T.lowerPush.measure) := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_of_ae T.ae_lower_contact] with t ht
    apply real_sign_nonneg
    rw [ht]
    exact sub_nonneg.mpr (S.lower_bound t)
  have hTU : (∫ t in Icc a b, Real.sign (S.path t - T.path t) ∂T.upperPush.measure) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_of_ae T.ae_upper_contact] with t ht
    apply real_sign_nonpos
    rw [ht]
    exact sub_nonpos.mpr (S.upper_bound t)
  linarith

end InterlacingDiffusions.Reflection
