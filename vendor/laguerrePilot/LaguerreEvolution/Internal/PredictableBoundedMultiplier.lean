module

public import LaguerreEvolution.Internal.L2BoundedMultiplier
public import LaguerreEvolution.Internal.ItoL2Process
import Mathlib.Tactic

/-! Bounded past-measurable multiplication on a deterministic future interval
preserves the concrete predictable-simple L² closure. -/

@[expose] public section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace LaguerreGeneral.Internal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable (ℱ : Filtration ℝ≥0 mΩ) (s t : ℝ≥0) (ξ : Ω → ℝ)
variable (hξ : StronglyMeasurable[ℱ s] ξ) (C : ℝ≥0)
variable (hb : ∀ᵐ ω ∂P, ‖ξ ω‖ ≤ (C : ℝ))

noncomputable def predictableWindowMultiplier : ℝ × Ω → ℝ :=
  fun z => (Ioc (s : ℝ) (t : ℝ)).indicator (fun _ => ξ z.2) z.1

include hξ in
lemma predictableWindowMultiplier_stronglyMeasurable :
    StronglyMeasurable (predictableWindowMultiplier s t ξ) := by
  have heq : predictableWindowMultiplier s t ξ = fun z : ℝ × Ω =>
      (Prod.fst ⁻¹' Ioc (s : ℝ) (t : ℝ)).indicator (fun z => ξ z.2) z := by
    funext z
    rfl
  rw [heq]
  exact ((hξ.mono (ℱ.le s)).comp_measurable measurable_snd).indicator
    (measurable_fst measurableSet_Ioc)

omit [IsProbabilityMeasure P] in
include hb in
lemma predictableWindowMultiplier_bound :
    ∀ᵐ z ∂volume.prod P, ‖predictableWindowMultiplier s t ξ z‖ ≤ (C : ℝ) := by
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := volume) (ν := P)).ae hb] with z hz
  by_cases h : z.1 ∈ Ioc (s : ℝ) (t : ℝ)
  · simpa only [predictableWindowMultiplier, indicator_of_mem h] using hz
  · simp only [predictableWindowMultiplier, indicator_of_notMem h, norm_zero, NNReal.coe_nonneg]

noncomputable def predictableWindowL2Multiplier :
    ((ℝ × Ω) →₂[volume.prod P] ℝ) →L[ℝ] ((ℝ × Ω) →₂[volume.prod P] ℝ) :=
  realL2BoundedMultiplier (predictableWindowMultiplier s t ξ)
    (predictableWindowMultiplier_stronglyMeasurable ℱ s t ξ hξ).aestronglyMeasurable C
    (predictableWindowMultiplier_bound s t ξ C hb)

noncomputable def predictableIntervalMultiply (q : PredictableInterval ℱ P) :
    PredictableInterval ℱ P where
  start := max s q.start
  stop := max (max s q.start) (min t q.stop)
  ordered := le_max_left _ _
  coefficient := fun ω => ξ ω * q.coefficient ω
  measurable := (hξ.mono (ℱ.mono (le_max_left _ _))).mul
    (q.measurable.mono (ℱ.mono (le_max_right _ _)))
  squareIntegrable := bounded_mul_memLp_two ξ (hξ.mono (ℱ.le s)).aestronglyMeasurable C hb
    q.squareIntegrable

omit [IsProbabilityMeasure P] in
lemma predictableIntervalMultiply_function (q : PredictableInterval ℱ P) :
    predictableIntervalFunction (predictableIntervalMultiply ℱ s t ξ hξ C hb q) =
      fun z => predictableWindowMultiplier s t ξ z * predictableIntervalFunction q z := by
  classical
  funext z
  have hm : z.1 ∈ Ioc ((max s q.start : ℝ≥0) : ℝ)
      ((max (max s q.start) (min t q.stop) : ℝ≥0) : ℝ) ↔
      z.1 ∈ Ioc (s : ℝ) (t : ℝ) ∧ z.1 ∈ Ioc (q.start : ℝ) (q.stop : ℝ) := by
    simp only [mem_Ioc, NNReal.coe_max, NNReal.coe_min, max_lt_iff, le_max_iff, le_min_iff]
    constructor
    · rintro ⟨⟨hs, ha⟩, (hs' | ha') | ⟨ht, hb'⟩⟩
      · exact False.elim ((not_lt_of_ge hs') hs)
      · exact False.elim ((not_lt_of_ge ha') ha)
      · exact ⟨⟨hs, ht⟩, ha, hb'⟩
    · rintro ⟨⟨hs, ht⟩, ha, hb'⟩
      exact ⟨⟨hs, ha⟩, Or.inr ⟨ht, hb'⟩⟩
  change (Ioc ((max s q.start : ℝ≥0) : ℝ)
    ((max (max s q.start) (min t q.stop) : ℝ≥0) : ℝ)).indicator
      (fun _ => ξ z.2 * q.coefficient z.2) z.1 = _
  simp only [indicator_apply, hm, predictableWindowMultiplier, predictableIntervalFunction]
  by_cases hs : z.1 ∈ Ioc (s : ℝ) (t : ℝ)
  <;> by_cases hq : z.1 ∈ Ioc (q.start : ℝ) (q.stop : ℝ)
  <;> simp only [hs, hq, and_self, and_false, false_and, ite_true, ite_false, zero_mul, mul_zero]

lemma predictableIntervalMultiply_lp (q : PredictableInterval ℱ P) :
    predictableWindowL2Multiplier ℱ s t ξ hξ C hb (predictableIntervalLp q) =
      predictableIntervalLp (predictableIntervalMultiply ℱ s t ξ hξ C hb q) := by
  apply Lp.ext
  filter_upwards [realL2BoundedMultiplier_coeFn (predictableWindowMultiplier s t ξ)
    (predictableWindowMultiplier_stronglyMeasurable ℱ s t ξ hξ).aestronglyMeasurable C
    (predictableWindowMultiplier_bound s t ξ C hb) (predictableIntervalLp q),
    (predictableIntervalFunction_memLp_two q).coeFn_toLp,
    (predictableIntervalFunction_memLp_two
      (predictableIntervalMultiply ℱ s t ξ hξ C hb q)).coeFn_toLp] with z hmul hq hprod
  change predictableWindowL2Multiplier ℱ s t ξ hξ C hb (predictableIntervalLp q) z = _ at hmul
  change predictableIntervalLp q z = _ at hq
  change predictableIntervalLp (predictableIntervalMultiply ℱ s t ξ hξ C hb q) z = _ at hprod
  rw [hmul, hq, hprod, predictableIntervalMultiply_function]

noncomputable def intervalMultiplyCombination :
    (PredictableInterval ℱ P →₀ ℝ) →ₗ[ℝ] (PredictableInterval ℱ P →₀ ℝ) :=
  Finsupp.linearCombination ℝ
    (fun q => Finsupp.single (predictableIntervalMultiply ℱ s t ξ hξ C hb q) 1)

lemma intervalInputCombination_multiply (x : PredictableInterval ℱ P →₀ ℝ) :
    predictableWindowL2Multiplier ℱ s t ξ hξ C hb (intervalInputCombination ℱ P x) =
      intervalInputCombination ℱ P (intervalMultiplyCombination ℱ s t ξ hξ C hb x) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single q c =>
    simp only [intervalInputCombination, intervalMultiplyCombination,
      Finsupp.linearCombination_single, map_smul, predictableIntervalMultiply_lp, one_smul]

lemma predictableL2Closure_multiply_mem (H : predictableL2Closure ℱ P) :
    predictableWindowL2Multiplier ℱ s t ξ hξ C hb H.val ∈ predictableL2Closure ℱ P := by
  refine (intervalInputInClosure_denseRange ℱ P).induction_on H ?_ ?_
  · exact (predictableL2Closure_isClosed ℱ P).preimage
      ((predictableWindowL2Multiplier ℱ s t ξ hξ C hb).continuous.comp continuous_subtype_val)
  · intro x
    rw [intervalInputInClosure_val, intervalInputCombination_multiply]
    exact Submodule.le_topologicalClosure _ ⟨intervalMultiplyCombination ℱ s t ξ hξ C hb x, rfl⟩

noncomputable def predictableL2Multiply :
    predictableL2Closure ℱ P →L[ℝ] predictableL2Closure ℱ P :=
  ((predictableWindowL2Multiplier ℱ s t ξ hξ C hb).comp
    (predictableL2Closure ℱ P).subtypeL).codRestrict (predictableL2Closure ℱ P)
      (predictableL2Closure_multiply_mem ℱ s t ξ hξ C hb)

lemma predictableL2Multiply_coeFn (H : predictableL2Closure ℱ P) :
    ((predictableL2Multiply ℱ s t ξ hξ C hb H).val : ℝ × Ω → ℝ) =ᵐ[volume.prod P]
      fun z => predictableWindowMultiplier s t ξ z * H.val z :=
  realL2BoundedMultiplier_coeFn (predictableWindowMultiplier s t ξ)
    (predictableWindowMultiplier_stronglyMeasurable ℱ s t ξ hξ).aestronglyMeasurable C
    (predictableWindowMultiplier_bound s t ξ C hb) H.val

lemma predictableL2Multiply_on_finite (x : PredictableInterval ℱ P →₀ ℝ) :
    predictableL2Multiply ℱ s t ξ hξ C hb (intervalInputInClosure ℱ P x) =
      intervalInputInClosure ℱ P (intervalMultiplyCombination ℱ s t ξ hξ C hb x) :=
  Subtype.ext (intervalInputCombination_multiply ℱ s t ξ hξ C hb x)

lemma predictableL2Multiply_norm_le (H : predictableL2Closure ℱ P) :
    ‖predictableL2Multiply ℱ s t ξ hξ C hb H‖ ≤ (C : ℝ) * ‖H‖ :=
  realL2BoundedMultiplier_norm_le (predictableWindowMultiplier s t ξ)
    (predictableWindowMultiplier_stronglyMeasurable ℱ s t ξ hξ).aestronglyMeasurable C
    (predictableWindowMultiplier_bound s t ξ C hb) H.val

end LaguerreGeneral.Internal
