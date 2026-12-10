module

public import LaguerreEvolution.Internal.PredictableBoundedMultiplier
import Mathlib.Tactic

/-! Bounded past-measurable coefficients pull out of the actual completed
stochastic integral over a deterministic future interval. -/

public section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace LaguerreGeneral.Internal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {B : ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure P] in
lemma predictableIntervalMultiply_increment (ℱ : Filtration ℝ≥0 mΩ)
    (s t : ℝ≥0) (hst : s ≤ t) (ξ : Ω → ℝ) (hξ : StronglyMeasurable[ℱ s] ξ)
    (C : ℝ≥0) (hb : ∀ᵐ ω ∂P, ‖ξ ω‖ ≤ (C : ℝ)) (q : PredictableInterval ℱ P) :
    (fun ω => (predictableIntervalMultiply ℱ s t ξ hξ C hb q).coefficient ω *
      (B (predictableIntervalMultiply ℱ s t ξ hξ C hb q).stop ω -
        B (predictableIntervalMultiply ℱ s t ξ hξ C hb q).start ω)) =
      fun ω => ξ ω * (brownianIntervalIntegral B q.start q.stop q.coefficient t ω -
        brownianIntervalIntegral B q.start q.stop q.coefficient s ω) := by
  funext ω
  change (ξ ω * q.coefficient ω) *
    (B (max (max s q.start) (min t q.stop)) ω - B (max s q.start) ω) =
      ξ ω * (q.coefficient ω * (B (min t q.stop) ω - B (min t q.start) ω) -
        q.coefficient ω * (B (min s q.stop) ω - B (min s q.start) ω))
  rcases le_total q.start s with has | hsa
  · rw [max_eq_left has, min_eq_right has, min_eq_right (has.trans hst)]
    rcases le_total q.stop s with hbs | hsb
    · simp only [min_eq_right hbs, min_eq_right (hbs.trans hst),
        max_eq_left hbs, sub_self, mul_zero]
    · rw [min_eq_left hsb, max_eq_right (le_min hst hsb)]
      ring
  · rw [max_eq_right hsa, min_eq_left hsa, min_eq_left (hsa.trans q.ordered)]
    rcases le_total t q.start with hta | hat
    · simp only [min_eq_left hta, min_eq_left (hta.trans q.ordered),
        max_eq_left hta, sub_self, mul_zero]
    · rw [min_eq_right hat, max_eq_right (le_min hat q.ordered)]
      ring

set_option backward.isDefEq.respectTransparency false in
lemma itoTerminalIsometry_bounded_pullout_elementary
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ a b, a ≤ b →
      Indep (MeasurableSpace.comap (fun ω => B b ω - B a ω) inferInstance) (ℱ a) P)
    (s t : ℝ≥0) (hst : s ≤ t) (ξ : Ω → ℝ) (hξ : StronglyMeasurable[ℱ s] ξ)
    (C : ℝ≥0) (hb : ∀ᵐ ω ∂P, ‖ξ ω‖ ≤ (C : ℝ)) (q : PredictableInterval ℱ P) :
    itoTerminalIsometry hB ℱ hBa hind
      (predictableL2Multiply ℱ s t ξ hξ C hb (intervalInputInClosure ℱ P (Finsupp.single q 1))) =
      realL2BoundedMultiplier ξ (hξ.mono (ℱ.le s)).aestronglyMeasurable C hb
        (itoL2Value hB ℱ hBa hind t (intervalInputInClosure ℱ P (Finsupp.single q 1)) -
          itoL2Value hB ℱ hBa hind s (intervalInputInClosure ℱ P (Finsupp.single q 1))) := by
  rw [predictableL2Multiply_on_finite]
  simp only [intervalMultiplyCombination, Finsupp.linearCombination_single, one_smul]
  rw [itoTerminalIsometry_on_elementary]
  apply Lp.ext
  filter_upwards [
    (predictable_brownian_step_memLp_two hB ℱ
      (predictableIntervalMultiply ℱ s t ξ hξ C hb q).start
      (predictableIntervalMultiply ℱ s t ξ hξ C hb q).stop
      (predictableIntervalMultiply ℱ s t ξ hξ C hb q).coefficient
      (predictableIntervalMultiply ℱ s t ξ hξ C hb q).measurable
      (predictableIntervalMultiply ℱ s t ξ hξ C hb q).squareIntegrable
      (hind _ _ (predictableIntervalMultiply ℱ s t ξ hξ C hb q).ordered)).coeFn_toLp,
    realL2BoundedMultiplier_coeFn ξ (hξ.mono (ℱ.le s)).aestronglyMeasurable C hb
      (itoL2Value hB ℱ hBa hind t (intervalInputInClosure ℱ P (Finsupp.single q 1)) -
        itoL2Value hB ℱ hBa hind s (intervalInputInClosure ℱ P (Finsupp.single q 1))),
    Lp.coeFn_sub
      (itoL2Value hB ℱ hBa hind t (intervalInputInClosure ℱ P (Finsupp.single q 1)))
      (itoL2Value hB ℱ hBa hind s (intervalInputInClosure ℱ P (Finsupp.single q 1))),
    itoL2Value_on_elementary_coeFn hB ℱ hBa hind t q,
    itoL2Value_on_elementary_coeFn hB ℱ hBa hind s q] with ω hq hmul hsub ht hs
  change predictableIntervalIntegralLp hB ℱ hind
    (predictableIntervalMultiply ℱ s t ξ hξ C hb q) ω = _ at hq
  rw [hq, hmul, hsub]
  simp only [Pi.sub_apply, ht, hs]
  exact congrFun (predictableIntervalMultiply_increment (B := B) ℱ s t hst ξ hξ C hb q) ω

set_option backward.isDefEq.respectTransparency false in
lemma itoTerminalIsometry_bounded_pullout
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ a b, a ≤ b →
      Indep (MeasurableSpace.comap (fun ω => B b ω - B a ω) inferInstance) (ℱ a) P)
    (s t : ℝ≥0) (hst : s ≤ t) (ξ : Ω → ℝ) (hξ : StronglyMeasurable[ℱ s] ξ)
    (C : ℝ≥0) (hb : ∀ᵐ ω ∂P, ‖ξ ω‖ ≤ (C : ℝ)) (H : predictableL2Closure ℱ P) :
    itoTerminalIsometry hB ℱ hBa hind (predictableL2Multiply ℱ s t ξ hξ C hb H) =
      realL2BoundedMultiplier ξ (hξ.mono (ℱ.le s)).aestronglyMeasurable C hb
        (itoL2Value hB ℱ hBa hind t H - itoL2Value hB ℱ hBa hind s H) := by
  refine (intervalInputInClosure_denseRange ℱ P).induction_on H ?_ ?_
  · exact isClosed_eq
      ((itoTerminalIsometry hB ℱ hBa hind).continuous.comp
        (predictableL2Multiply ℱ s t ξ hξ C hb).continuous)
      ((realL2BoundedMultiplier ξ (hξ.mono (ℱ.le s)).aestronglyMeasurable C hb).continuous.comp
        ((itoL2Value hB ℱ hBa hind t).continuous.sub (itoL2Value hB ℱ hBa hind s).continuous))
  · intro x
    classical
    induction x using Finsupp.induction_linear with
    | zero => simp only [map_zero, sub_self]
    | add x y hx hy =>
      simp only [map_add]
      rw [add_sub_add_comm, map_add, hx, hy]
    | single q c =>
      have he : Finsupp.single q c = c • Finsupp.single q (1 : ℝ) := by simp
      rw [he]
      simp only [map_smul, ← smul_sub,
        itoTerminalIsometry_bounded_pullout_elementary hB ℱ hBa hind s t hst ξ hξ C hb q]

lemma itoTerminalIsometry_bounded_pullout_coeFn
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ a b, a ≤ b →
      Indep (MeasurableSpace.comap (fun ω => B b ω - B a ω) inferInstance) (ℱ a) P)
    (s t : ℝ≥0) (hst : s ≤ t) (ξ : Ω → ℝ) (hξ : StronglyMeasurable[ℱ s] ξ)
    (C : ℝ≥0) (hb : ∀ᵐ ω ∂P, ‖ξ ω‖ ≤ (C : ℝ)) (H : predictableL2Closure ℱ P) :
    (itoTerminalIsometry hB ℱ hBa hind (predictableL2Multiply ℱ s t ξ hξ C hb H) : Ω → ℝ) =ᵐ[P]
      fun ω => ξ ω * (itoL2Value hB ℱ hBa hind t H ω - itoL2Value hB ℱ hBa hind s H ω) := by
  rw [itoTerminalIsometry_bounded_pullout hB ℱ hBa hind s t hst ξ hξ C hb H]
  filter_upwards [realL2BoundedMultiplier_coeFn ξ (hξ.mono (ℱ.le s)).aestronglyMeasurable C hb
    (itoL2Value hB ℱ hBa hind t H - itoL2Value hB ℱ hBa hind s H),
    Lp.coeFn_sub (itoL2Value hB ℱ hBa hind t H) (itoL2Value hB ℱ hBa hind s H)]
    with ω hmul hsub
  rw [hmul, hsub]
  rfl

end LaguerreGeneral.Internal
