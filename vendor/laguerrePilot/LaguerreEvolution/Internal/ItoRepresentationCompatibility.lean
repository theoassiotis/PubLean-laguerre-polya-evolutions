module

public import LaguerreEvolution.Internal.ItoL2Extension
public import LaguerreEvolution.Internal.SimpleItoProcess
import Mathlib.Tactic

/-! Refinement and agreement with the previously proved finite simple sums. -/

public section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma predictableIntervalLp_split {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (q : PredictableInterval ℱ P) (c : ℝ≥0) (hac : q.start ≤ c) (hcb : c ≤ q.stop) :
    predictableIntervalLp q =
      predictableIntervalLp (⟨q.start, c, hac, q.coefficient, q.measurable, q.squareIntegrable⟩ : PredictableInterval ℱ P) +
      predictableIntervalLp (⟨c, q.stop, hcb, q.coefficient,
        q.measurable.mono (ℱ.mono hac), q.squareIntegrable⟩ : PredictableInterval ℱ P) := by
  let qL : PredictableInterval ℱ P := ⟨q.start, c, hac, q.coefficient, q.measurable, q.squareIntegrable⟩
  let qR : PredictableInterval ℱ P := ⟨c, q.stop, hcb, q.coefficient,
    q.measurable.mono (ℱ.mono hac), q.squareIntegrable⟩
  change predictableIntervalLp q = predictableIntervalLp qL + predictableIntervalLp qR
  apply Lp.ext
  filter_upwards [(predictableIntervalFunction_memLp_two q).coeFn_toLp,
    (predictableIntervalFunction_memLp_two qL).coeFn_toLp,
    (predictableIntervalFunction_memLp_two qR).coeFn_toLp,
    Lp.coeFn_add (predictableIntervalLp qL) (predictableIntervalLp qR)] with z hq hL hR hadd
  change predictableIntervalLp q z = predictableIntervalFunction q z at hq
  change predictableIntervalLp qL z = predictableIntervalFunction qL z at hL
  change predictableIntervalLp qR z = predictableIntervalFunction qR z at hR
  rw [hadd]
  change predictableIntervalLp q z = predictableIntervalLp qL z + predictableIntervalLp qR z
  rw [hq, hL, hR]
  change (Ioc (q.start : ℝ) (q.stop : ℝ)).indicator (fun _ => q.coefficient z.2) z.1 =
    (Ioc (q.start : ℝ) (c : ℝ)).indicator (fun _ => q.coefficient z.2) z.1 +
    (Ioc (c : ℝ) (q.stop : ℝ)).indicator (fun _ => q.coefficient z.2) z.1
  have hac' : (q.start : ℝ) ≤ (c : ℝ) := hac
  have hcb' : (c : ℝ) ≤ (q.stop : ℝ) := hcb
  rw [← Ioc_union_Ioc_eq_Ioc hac' hcb',
    Set.indicator_union_of_disjoint (Ioc_disjoint_Ioc_of_le (le_refl (c : ℝ)))]

lemma predictableIntervalIntegralLp_split {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBadp : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (q : PredictableInterval ℱ P) (c : ℝ≥0) (hac : q.start ≤ c) (hcb : c ≤ q.stop) :
    predictableIntervalIntegralLp hB ℱ hind q =
      predictableIntervalIntegralLp hB ℱ hind
        (⟨q.start, c, hac, q.coefficient, q.measurable, q.squareIntegrable⟩ : PredictableInterval ℱ P) +
      predictableIntervalIntegralLp hB ℱ hind
        (⟨c, q.stop, hcb, q.coefficient, q.measurable.mono (ℱ.mono hac), q.squareIntegrable⟩ : PredictableInterval ℱ P) := by
  let qL : PredictableInterval ℱ P := ⟨q.start, c, hac, q.coefficient, q.measurable, q.squareIntegrable⟩
  let qR : PredictableInterval ℱ P := ⟨c, q.stop, hcb, q.coefficient,
    q.measurable.mono (ℱ.mono hac), q.squareIntegrable⟩
  have hinput : intervalInputCombination ℱ P (Finsupp.single q 1) =
      intervalInputCombination ℱ P (Finsupp.single qL 1 + Finsupp.single qR 1) := by
    simp only [map_add, intervalInputCombination, Finsupp.linearCombination_single, one_smul]
    exact predictableIntervalLp_split q c hac hcb
  have h := intervalIntegralCombination_eq_of_input_eq hB ℱ hBadp hind
    (Finsupp.single q 1) (Finsupp.single qL 1 + Finsupp.single qR 1) hinput
  simpa only [map_add, intervalIntegralCombination, Finsupp.linearCombination_single, one_smul] using h

set_option backward.isDefEq.respectTransparency false in
lemma itoTerminalIsometry_on_simpleItoSum {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBadp : StronglyAdapted ℱ B)
    (hind : ∀ s u, s ≤ u →
      Indep (MeasurableSpace.comap (fun ω => B u ω - B s ω) inferInstance) (ℱ s) P)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (ξ : ℕ → Ω → ℝ)
    (hξ : ∀ i, StronglyMeasurable[ℱ (t i)] (ξ i)) (hξ2 : ∀ i, MemLp (ξ i) 2 P) (N : ℕ) :
    let q : ℕ → PredictableInterval ℱ P := fun i => ⟨t i, t (i + 1), ht i.le_succ, ξ i, hξ i, hξ2 i⟩
    itoTerminalIsometry hB ℱ hBadp hind
      (intervalInputInClosure ℱ P (∑ i ∈ Finset.range N, Finsupp.single (q i) 1)) =
      (simpleItoSum_memLp_two hB ℱ t ξ hξ hξ2
        (fun i => hind (t i) (t (i + 1)) (ht i.le_succ)) N).toLp (simpleItoSum B t ξ N) := by
  let q : ℕ → PredictableInterval ℱ P := fun i => ⟨t i, t (i + 1), ht i.le_succ, ξ i, hξ i, hξ2 i⟩
  change itoTerminalIsometry hB ℱ hBadp hind
    (intervalInputInClosure ℱ P (∑ i ∈ Finset.range N, Finsupp.single (q i) 1)) = _
  rw [itoTerminalIsometry_on_finite]
  apply Lp.ext
  filter_upwards [intervalIntegralCombination_coeFn hB ℱ hind
      (∑ i ∈ Finset.range N, Finsupp.single (q i) 1),
    (simpleItoSum_memLp_two hB ℱ t ξ hξ hξ2
      (fun i => hind (t i) (t (i + 1)) (ht i.le_succ)) N).coeFn_toLp] with ω hleft hright
  rw [hleft, hright]
  simp only [intervalIntegralFunctionCombination, map_sum, Finsupp.linearCombination_single,
    one_smul, Finset.sum_apply]
  rfl

end LaguerreGeneral.Internal
