module

public import LaguerreEvolution.Internal.ItoL2Extension
public import LaguerreEvolution.Internal.L2Indicator
import Mathlib.Tactic

/-! Deterministic-time truncation preserves the actual predictable-simple L²
closure. No larger predictable-density assertion is used. -/

@[expose] public section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace LaguerreGeneral.Internal

def itoTimeWindow {Ω : Type*} (t : ℝ≥0) : Set (ℝ × Ω) :=
  Prod.fst ⁻¹' Ioc 0 (t : ℝ)

lemma itoTimeWindow_measurable {Ω : Type*} [MeasurableSpace Ω] (t : ℝ≥0) :
    MeasurableSet (itoTimeWindow (Ω := Ω) t) :=
  measurable_fst measurableSet_Ioc

def predictableIntervalTruncate {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (t : ℝ≥0)
    (q : PredictableInterval ℱ P) : PredictableInterval ℱ P :=
  ⟨q.start, max q.start (min t q.stop), le_max_left _ _,
    q.coefficient, q.measurable, q.squareIntegrable⟩

lemma predictableIntervalTruncate_function {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (t : ℝ≥0)
    (q : PredictableInterval ℱ P) :
    predictableIntervalFunction (predictableIntervalTruncate t q) =
      (itoTimeWindow t).indicator (predictableIntervalFunction q) := by
  classical
  funext z
  have hm : z.1 ∈ Ioc (q.start : ℝ) ((max q.start (min t q.stop) : ℝ≥0) : ℝ) ↔
      z.1 ∈ Ioc (q.start : ℝ) (q.stop : ℝ) ∧ z.1 ∈ Ioc 0 (t : ℝ) := by
    simp only [mem_Ioc, NNReal.coe_max, NNReal.coe_min, le_max_iff, le_min_iff]
    constructor
    · rintro ⟨ha, hb | ⟨ht, hb⟩⟩
      · exact False.elim ((not_lt_of_ge hb) ha)
      · exact ⟨⟨ha, hb⟩, lt_of_le_of_lt q.start.coe_nonneg ha, ht⟩
    · rintro ⟨⟨ha, hb⟩, _, ht⟩
      exact ⟨ha, Or.inr ⟨ht, hb⟩⟩
  change (Ioc (q.start : ℝ) ((max q.start (min t q.stop) : ℝ≥0) : ℝ)).indicator
      (fun _ => q.coefficient z.2) z.1 =
    (itoTimeWindow t).indicator (predictableIntervalFunction q) z
  simp only [indicator_apply, hm]
  by_cases hq : z.1 ∈ Ioc (q.start : ℝ) (q.stop : ℝ)
  <;> by_cases ht : z.1 ∈ Ioc 0 (t : ℝ)
  <;> simp only [indicator_apply, hq, ht, itoTimeWindow, mem_preimage,
    predictableIntervalFunction, and_self, and_false, false_and, ite_true, ite_false]

lemma predictableIntervalTruncate_lp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (t : ℝ≥0) (q : PredictableInterval ℱ P) :
    realL2Indicator (itoTimeWindow t) (itoTimeWindow_measurable t) (predictableIntervalLp q) =
      predictableIntervalLp (predictableIntervalTruncate t q) := by
  apply Lp.ext
  filter_upwards [realL2Indicator_coeFn (itoTimeWindow t) (itoTimeWindow_measurable t)
      (predictableIntervalLp q),
    (predictableIntervalFunction_memLp_two q).coeFn_toLp,
    (predictableIntervalFunction_memLp_two (predictableIntervalTruncate t q)).coeFn_toLp]
      with z hcut hq htr
  change predictableIntervalLp q z = predictableIntervalFunction q z at hq
  change predictableIntervalLp (predictableIntervalTruncate t q) z =
    predictableIntervalFunction (predictableIntervalTruncate t q) z at htr
  rw [hcut, htr, predictableIntervalTruncate_function]
  by_cases hz : z ∈ itoTimeWindow t
  · simpa only [indicator_of_mem hz] using hq
  · simp only [indicator_of_notMem hz]

noncomputable def intervalTruncateCombination {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (t : ℝ≥0) :
    (PredictableInterval ℱ P →₀ ℝ) →ₗ[ℝ] (PredictableInterval ℱ P →₀ ℝ) :=
  Finsupp.linearCombination ℝ (fun q => Finsupp.single (predictableIntervalTruncate t q) 1)

lemma intervalInputCombination_truncate {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsProbabilityMeasure P]
    (t : ℝ≥0) (x : PredictableInterval ℱ P →₀ ℝ) :
    realL2Indicator (itoTimeWindow t) (itoTimeWindow_measurable t) (intervalInputCombination ℱ P x) =
      intervalInputCombination ℱ P (intervalTruncateCombination ℱ P t x) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single q c =>
    simp only [intervalInputCombination, intervalTruncateCombination,
      Finsupp.linearCombination_single, map_smul, predictableIntervalTruncate_lp,
      one_smul]

lemma predictableL2Closure_truncate_mem {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsProbabilityMeasure P]
    (t : ℝ≥0) (H : predictableL2Closure ℱ P) :
    realL2Indicator (itoTimeWindow t) (itoTimeWindow_measurable t) H.val ∈
      predictableL2Closure ℱ P := by
  refine (intervalInputInClosure_denseRange ℱ P).induction_on H ?_ ?_
  · exact (predictableL2Closure_isClosed ℱ P).preimage
      ((realL2Indicator (itoTimeWindow t) (itoTimeWindow_measurable t)).continuous.comp
        continuous_subtype_val)
  · intro x
    rw [intervalInputInClosure_val, intervalInputCombination_truncate]
    exact Submodule.le_topologicalClosure _ ⟨intervalTruncateCombination ℱ P t x, rfl⟩

noncomputable def predictableL2Truncate {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsProbabilityMeasure P] (t : ℝ≥0) :
    predictableL2Closure ℱ P →L[ℝ] predictableL2Closure ℱ P :=
  ((realL2Indicator (itoTimeWindow t) (itoTimeWindow_measurable t)).comp
    (predictableL2Closure ℱ P).subtypeL).codRestrict (predictableL2Closure ℱ P)
      (predictableL2Closure_truncate_mem ℱ P t)

lemma predictableL2Truncate_val {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsProbabilityMeasure P]
    (t : ℝ≥0) (H : predictableL2Closure ℱ P) :
    (predictableL2Truncate ℱ P t H).val =
      realL2Indicator (itoTimeWindow t) (itoTimeWindow_measurable t) H.val := rfl

lemma predictableL2Truncate_coeFn {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsProbabilityMeasure P]
    (t : ℝ≥0) (H : predictableL2Closure ℱ P) :
    ((predictableL2Truncate ℱ P t H).val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
      (itoTimeWindow t).indicator H.val :=
  realL2Indicator_coeFn (itoTimeWindow t) (itoTimeWindow_measurable t) H.val

lemma predictableL2Truncate_on_finite {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsProbabilityMeasure P]
    (t : ℝ≥0) (x : PredictableInterval ℱ P →₀ ℝ) :
    predictableL2Truncate ℱ P t (intervalInputInClosure ℱ P x) =
      intervalInputInClosure ℱ P (intervalTruncateCombination ℱ P t x) :=
  Subtype.ext (intervalInputCombination_truncate ℱ P t x)

lemma predictableL2Truncate_norm_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsProbabilityMeasure P]
    (t : ℝ≥0) (H : predictableL2Closure ℱ P) :
    ‖predictableL2Truncate ℱ P t H‖ ≤ ‖H‖ :=
  realL2Indicator_norm_le (itoTimeWindow t) (itoTimeWindow_measurable t) H.val

lemma predictableL2Truncate_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsProbabilityMeasure P]
    (H : predictableL2Closure ℱ P) : predictableL2Truncate ℱ P 0 H = 0 := by
  apply Subtype.ext
  change realL2Indicator (itoTimeWindow 0) (itoTimeWindow_measurable 0) H.val =
    (0 : (ℝ × Ω) →₂[volume.prod P] ℝ)
  apply Lp.ext
  filter_upwards [realL2Indicator_coeFn (itoTimeWindow 0) (itoTimeWindow_measurable 0) H.val,
    Lp.coeFn_zero ℝ 2 (volume.prod P)] with z hz hzero
  rw [hz, hzero]
  simp [itoTimeWindow]

lemma predictableL2Truncate_min {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsProbabilityMeasure P]
    (s t : ℝ≥0) (H : predictableL2Closure ℱ P) :
    predictableL2Truncate ℱ P s (predictableL2Truncate ℱ P t H) =
      predictableL2Truncate ℱ P (min s t) H := by
  apply Subtype.ext
  change realL2Indicator (itoTimeWindow s) (itoTimeWindow_measurable s)
      (realL2Indicator (itoTimeWindow t) (itoTimeWindow_measurable t) H.val) =
    realL2Indicator (itoTimeWindow (min s t)) (itoTimeWindow_measurable (min s t)) H.val
  rw [realL2Indicator_inter]
  have heq : itoTimeWindow (Ω := Ω) s ∩ itoTimeWindow t = itoTimeWindow (min s t) := by
    ext z
    simp only [itoTimeWindow, mem_inter_iff, mem_preimage, mem_Ioc, NNReal.coe_min, le_min_iff]
    tauto
  simp only [heq]

end LaguerreGeneral.Internal
