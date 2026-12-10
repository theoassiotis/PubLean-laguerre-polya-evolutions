module

public import LaguerreEvolution.Internal.BrownianIntervalCovariance
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

/-! Actual elementary predictable integrands as classes in time×probability L².
No independence is required between their coefficients. -/

@[expose] public section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory InnerProductSpace

namespace LaguerreGeneral.Internal

structure PredictableInterval {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) where
  start : ℝ≥0
  stop : ℝ≥0
  ordered : start ≤ stop
  coefficient : Ω → ℝ
  measurable : StronglyMeasurable[ℱ start] coefficient
  squareIntegrable : MemLp coefficient 2 P

noncomputable def predictableIntervalFunction {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (q : PredictableInterval ℱ P) : ℝ × Ω → ℝ :=
  fun z => (Ioc (q.start : ℝ) (q.stop : ℝ)).indicator (fun _ => q.coefficient z.2) z.1

lemma predictableIntervalFunction_eq_prod {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (q : PredictableInterval ℱ P) :
    predictableIntervalFunction q = fun z =>
      (Ioc (q.start : ℝ) (q.stop : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) z.1 * q.coefficient z.2 := by
  funext z
  by_cases hz : z.1 ∈ Ioc (q.start : ℝ) (q.stop : ℝ)
  · simp only [predictableIntervalFunction, indicator_of_mem hz, one_mul]
  · simp only [predictableIntervalFunction, indicator_of_notMem hz, zero_mul]

lemma predictableIntervalFunction_stronglyMeasurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (q : PredictableInterval ℱ P) :
    StronglyMeasurable (predictableIntervalFunction q) := by
  rw [predictableIntervalFunction_eq_prod]
  exact ((stronglyMeasurable_const.indicator measurableSet_Ioc).comp_measurable measurable_fst).mul
    ((q.measurable.mono (ℱ.le q.start)).comp_measurable measurable_snd)

set_option backward.isDefEq.respectTransparency false in
lemma predictableIntervalFunction_memLp_two {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] (q : PredictableInterval ℱ P) :
    MemLp (predictableIntervalFunction q) 2 (volume.prod P) := by
  apply (memLp_two_iff_integrable_sq (predictableIntervalFunction_stronglyMeasurable q).aestronglyMeasurable).mpr
  have hi : Integrable ((Ioc (q.start : ℝ) (q.stop : ℝ)).indicator (fun _ : ℝ => (1 : ℝ))) volume := by
    apply (integrable_indicator_iff measurableSet_Ioc).mpr
    exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hp := hi.mul_prod q.squareIntegrable.integrable_sq
  convert! hp using 1
  ext z
  by_cases hz : z.1 ∈ Ioc (q.start : ℝ) (q.stop : ℝ)
  · simp only [predictableIntervalFunction, indicator_of_mem hz, one_mul]
  · simp only [predictableIntervalFunction, indicator_of_notMem hz, zero_mul, zero_pow (by decide : 2 ≠ 0)]

noncomputable def predictableIntervalLp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] (q : PredictableInterval ℱ P) :
    (ℝ × Ω) →₂[volume.prod P] ℝ :=
  (predictableIntervalFunction_memLp_two q).toLp (predictableIntervalFunction q)

noncomputable def predictableIntervalIntegralLp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (q : PredictableInterval ℱ P) : Ω →₂[P] ℝ :=
  (predictable_brownian_step_memLp_two hB ℱ q.start q.stop q.coefficient
    q.measurable q.squareIntegrable (hind q.start q.stop q.ordered)).toLp
      (fun ω => q.coefficient ω * (B q.stop ω - B q.start ω))

set_option backward.isDefEq.respectTransparency false in
lemma realL2_inner_toLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ z, f z * g z ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with z hfz hgz
  simp only [RCLike.inner_apply, hfz, hgz, conj_trivial, mul_comm]

set_option backward.isDefEq.respectTransparency false in
lemma predictableIntervalLp_inner {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (q r : PredictableInterval ℱ P) :
    ⟪predictableIntervalLp q, predictableIntervalLp r⟫_ℝ =
      max (((min q.stop r.stop : ℝ≥0) : ℝ) - ((max q.start r.start : ℝ≥0) : ℝ)) 0 *
        ∫ ω, q.coefficient ω * r.coefficient ω ∂P := by
  rw [predictableIntervalLp, predictableIntervalLp, realL2_inner_toLp]
  have hs : Ioc (q.start : ℝ) (q.stop : ℝ) ∩ Ioc (r.start : ℝ) (r.stop : ℝ) =
      Ioc (max (q.start : ℝ) (r.start : ℝ)) (min (q.stop : ℝ) (r.stop : ℝ)) := by
    ext x
    simp only [mem_inter_iff, mem_Ioc, max_lt_iff, le_min_iff]
    tauto
  have heq : (fun z : ℝ × Ω => predictableIntervalFunction q z * predictableIntervalFunction r z) =
      fun z => (Ioc (max (q.start : ℝ) (r.start : ℝ)) (min (q.stop : ℝ) (r.stop : ℝ))).indicator
        (fun _ : ℝ => (1 : ℝ)) z.1 * (q.coefficient z.2 * r.coefficient z.2) := by
    funext z
    rw [← hs]
    by_cases hq : z.1 ∈ Ioc (q.start : ℝ) (q.stop : ℝ)
    <;> by_cases hr : z.1 ∈ Ioc (r.start : ℝ) (r.stop : ℝ)
    <;> simp [predictableIntervalFunction, hq, hr]
  rw [heq]
  have hp := integral_prod_mul (μ := volume) (ν := P)
    ((Ioc (max (q.start : ℝ) (r.start : ℝ)) (min (q.stop : ℝ) (r.stop : ℝ))).indicator (fun _ : ℝ => (1 : ℝ)))
    (fun ω => q.coefficient ω * r.coefficient ω)
  convert! hp using 1
  rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Ioc, NNReal.coe_min, NNReal.coe_max]

lemma predictableIntervalIntegralLp_inner {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBadp : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (q r : PredictableInterval ℱ P) :
    ⟪predictableIntervalIntegralLp hB ℱ hind q, predictableIntervalIntegralLp hB ℱ hind r⟫_ℝ =
      ⟪predictableIntervalLp q, predictableIntervalLp r⟫_ℝ := by
  rw [predictableIntervalIntegralLp, predictableIntervalIntegralLp, realL2_inner_toLp, predictableIntervalLp_inner]
  exact predictable_increment_product_overlap hB ℱ hBadp q.start q.stop r.start r.stop
    q.ordered r.ordered q.coefficient r.coefficient q.measurable r.measurable
    q.squareIntegrable r.squareIntegrable hind

end LaguerreGeneral.Internal
