module

public import GLNSpde.Draft.Processes
public import LaguerreEvolution.Internal.DriftPrimitiveMesh
import LaguerrePolyaEvolutions.MartingaleFiniteVariationProduct
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Weighted mesh sums for a time primitive with bounded progressive density.
The deterministic step-function identity and pathwise limit are reused from
`LaguerreEvolution.Internal.DriftPrimitiveMesh` at the pinned Laguerre revision. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology
open GLNSpde.Draft LaguerreGeneral.Internal

namespace LaguerrePolyaEvolutions

/-- The left-endpoint sum against the increments of the time primitive of `b`. -/
def weightedPrimitiveMeshSum {Ω : Type} (H b : Process Ω ℝ) (T : Time)
    (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), H (uniformItoTime T n j) ω *
    (timeIntegral (fun q => b q ω) (uniformItoTime T n (j + 1)) -
      timeIntegral (fun q => b q ω) (uniformItoTime T n j))

private theorem timeIntegral_eq_timeIntegralPrimitive (b : Time → ℝ) (t : Time) :
    timeIntegral b t = timeIntegralPrimitive (fun r : ℝ => b r.toNNReal) t :=
  intervalIntegral.integral_of_le t.coe_nonneg

section Progressive

variable {Ω : Type} [m : MeasurableSpace Ω] {F : Filtration Time m}
    {H b : Process Ω ℝ}

theorem intervalIntegrable_progressive_fiber
    (hb : IsStronglyProgressive F b) {Cb : ℝ} (hbC : ∀ t ω, ‖b t ω‖ ≤ Cb)
    (ω : Ω) (s t : ℝ) :
    IntervalIntegrable (fun r : ℝ => b r.toNNReal ω) volume s t := by
  rw [intervalIntegrable_iff]
  let : IsFiniteMeasure (volume.restrict (uIoc s t)) := by unfold uIoc; infer_instance
  have hm := (stronglyMeasurable_process_of_progressive hb).comp_measurable
    (continuous_real_toNNReal.measurable.prodMk (measurable_const (a := ω)))
  exact Integrable.of_bound hm.aestronglyMeasurable Cb
    (Eventually.of_forall fun r => hbC r.toNNReal ω)

/-- Ordered increments of a bounded progressive primitive obey the time Lipschitz bound. -/
theorem norm_timeIntegral_sub_le_of_progressive
    (hb : IsStronglyProgressive F b) {Cb : ℝ} (hbC : ∀ t ω, ‖b t ω‖ ≤ Cb)
    (ω : Ω) {s t : Time} (hst : s ≤ t) :
    ‖timeIntegral (fun q => b q ω) t - timeIntegral (fun q => b q ω) s‖ ≤
      Cb * ((t : ℝ) - (s : ℝ)) := by
  have hst' : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
  rw [timeIntegral_eq_timeIntegralPrimitive, timeIntegral_eq_timeIntegralPrimitive,
    timeIntegralPrimitive_increment _ (intervalIntegrable_progressive_fiber hb hbC ω) s t hst,
    ← intervalIntegral.integral_of_le hst']
  simpa only [abs_of_nonneg (sub_nonneg.mpr hst')] using
    intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (s : ℝ)) (b := (t : ℝ)) (C := Cb) (fun r _ => hbC r.toNNReal ω)

/-- Exact representation by the time integral of the predictable left-endpoint
step function times the density, supported on the same finite horizon. -/
theorem weightedPrimitiveMeshSum_eq_intervalIntegral
    (hb : IsStronglyProgressive F b) {Cb : ℝ} (hbC : ∀ t ω, ‖b t ω‖ ≤ Cb)
    (T : Time) (n : ℕ) (ω : Ω) :
    weightedPrimitiveMeshSum H b T n ω =
      ∫ r in (0 : ℝ)..(T : ℝ), predictableStepFunction H T n (r, ω) * b r.toNNReal ω := by
  have heq (r : ℝ) :
      predictableStepFunction (fun t (_ : Unit) => H t ω) T n (r, ()) =
        predictableStepFunction H T n (r, ω) := rfl
  rw [weightedPrimitiveMeshSum]
  simp_rw [timeIntegral_eq_timeIntegralPrimitive]
  rw [timeIntegralPrimitive_weightedSum_eq_integral _ (intervalIntegrable_progressive_fiber hb hbC ω)
    (fun t => H t ω) T n]
  simp_rw [heq]
  rw [intervalIntegral.integral_of_le T.coe_nonneg]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr => by
    rw [predictableStepFunction_outside H T n (r, ω) hr, zero_mul]).symm

/-- The mesh sum converges pathwise, allowing the density to jump at a stop. -/
theorem weightedPrimitiveMeshSum_tendsto
    (hb : IsStronglyProgressive F b) (hHc : ∀ ω, Continuous (fun t => H t ω))
    {Cb : ℝ} (hbC : ∀ t ω, ‖b t ω‖ ≤ Cb) (T : Time) (ω : Ω) :
    Tendsto (fun n => weightedPrimitiveMeshSum H b T n ω) atTop
      (𝓝 (timeIntegral (fun q => H q ω * b q ω) T)) := by
  simp_rw [weightedPrimitiveMeshSum, timeIntegral_eq_timeIntegralPrimitive]
  exact timeIntegralPrimitive_weightedSum_tendsto _ (intervalIntegrable_progressive_fiber hb hbC ω)
    (fun q => H q ω) (hHc ω) T

/-- A common bound for all mesh sums for bounded weights and densities. -/
theorem norm_weightedPrimitiveMeshSum_le
    (hb : IsStronglyProgressive F b) {Cb CH : ℝ}
    (hbC : ∀ t ω, ‖b t ω‖ ≤ Cb) (hHC : ∀ t ω, ‖H t ω‖ ≤ CH)
    (T : Time) (n : ℕ) (ω : Ω) :
    ‖weightedPrimitiveMeshSum H b T n ω‖ ≤ CH * Cb * (T : ℝ) := by
  have hC : 0 ≤ CH := (norm_nonneg (H 0 ω)).trans (hHC 0 ω)
  rw [weightedPrimitiveMeshSum_eq_intervalIntegral hb hbC]
  simpa only [sub_zero, abs_of_nonneg T.coe_nonneg] using
    intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := (T : ℝ)) (C := CH * Cb) (fun r hr => by
        have hr' : r ∈ Ioc (0 : ℝ) (T : ℝ) := by
          rwa [uIoc_of_le T.coe_nonneg] at hr
        have hs := predictableStepFunction_bound H T ⟨CH, hC⟩ n (r, ω) (fun q => hHC q ω)
        rw [indicator_of_mem (show (r, ω) ∈ itoTimeWindow T from hr')] at hs
        rw [norm_mul]
        exact mul_le_mul hs (hbC r.toNNReal ω) (norm_nonneg _) hC)

/-- Each bounded primitive mesh sum is strongly measurable in the sample. -/
theorem stronglyMeasurable_weightedPrimitiveMeshSum
    (hb : IsStronglyProgressive F b) (hHm : ∀ t, StronglyMeasurable (H t))
    (T : Time) (n : ℕ) :
    StronglyMeasurable (weightedPrimitiveMeshSum H b T n) := by
  have hB (q : Time) : StronglyMeasurable (fun ω => timeIntegral (fun u => b u ω) q) :=
    (stronglyAdapted_timeIntegral_of_progressive hb q).mono (F.le q)
  apply Measurable.stronglyMeasurable
  unfold weightedPrimitiveMeshSum
  exact Finset.measurable_sum _ fun j _ => (hHm _).measurable.mul
    ((hB _).measurable.sub (hB _).measurable)

omit m in
private theorem norm_weightedTimeIntegral_le {Cb CH : ℝ}
    (hbC : ∀ t ω, ‖b t ω‖ ≤ Cb) (hHC : ∀ t ω, ‖H t ω‖ ≤ CH) (T : Time) (ω : Ω) :
    ‖timeIntegral (fun q => H q ω * b q ω) T‖ ≤ CH * Cb * (T : ℝ) := by
  have hC : 0 ≤ CH := (norm_nonneg (H 0 ω)).trans (hHC 0 ω)
  unfold timeIntegral
  simpa only [sub_zero, abs_of_nonneg T.coe_nonneg] using
    intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := (T : ℝ)) (C := CH * Cb) (fun r _ => by
        rw [norm_mul]
        exact mul_le_mul (hHC r.toNNReal ω) (hbC r.toNNReal ω) (norm_nonneg _) hC)

/-- The weighted time primitive is a strongly measurable function of the sample. -/
theorem stronglyMeasurable_weightedTimeIntegral
    (hb : IsStronglyProgressive F b) (hHc : ∀ ω, Continuous (fun t => H t ω))
    (hHm : ∀ t, StronglyMeasurable (H t)) {Cb : ℝ} (hbC : ∀ t ω, ‖b t ω‖ ≤ Cb)
    (T : Time) :
    StronglyMeasurable (fun ω => timeIntegral (fun q => H q ω * b q ω) T) := by
  apply stronglyMeasurable_of_tendsto atTop (stronglyMeasurable_weightedPrimitiveMeshSum hb hHm T)
  exact tendsto_pi_nhds.mpr (weightedPrimitiveMeshSum_tendsto hb hHc hbC T)

/-- The bounded, pathwise continuous left multiplier gives L¹ convergence on any
finite measure on the original sample space. -/
theorem weightedPrimitiveMeshSum_tendsto_L1 {P : Measure Ω} [IsFiniteMeasure P]
    (hb : IsStronglyProgressive F b) (hHc : ∀ ω, Continuous (fun t => H t ω))
    (hHm : ∀ t, StronglyMeasurable (H t)) {Cb CH : ℝ}
    (hbC : ∀ t ω, ‖b t ω‖ ≤ Cb) (hHC : ∀ t ω, ‖H t ω‖ ≤ CH) (T : Time) :
    Tendsto
      (fun n => ∫ ω, ‖weightedPrimitiveMeshSum H b T n ω -
        timeIntegral (fun q => H q ω * b q ω) T‖ ∂P)
      atTop (𝓝 0) := by
  let A (ω : Ω) := timeIntegral (fun q => H q ω * b q ω) T
  have hmA := stronglyMeasurable_weightedTimeIntegral hb hHc hHm hbC T
  have h := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun n ω => ‖weightedPrimitiveMeshSum H b T n ω - A ω‖) (f := fun _ => 0)
    (fun _ => 2 * (CH * Cb * (T : ℝ)))
    (fun n => (((stronglyMeasurable_weightedPrimitiveMeshSum hb hHm T n).sub hmA).norm).aestronglyMeasurable)
    (integrable_const _)
    (fun n => Eventually.of_forall fun ω => by
      rw [norm_norm]
      exact (norm_sub_le _ _).trans (by
        linarith [norm_weightedPrimitiveMeshSum_le hb hbC hHC T n ω,
          norm_weightedTimeIntegral_le hbC hHC T ω]))
    (Eventually.of_forall fun ω => by
      simpa only [A, sub_self, norm_zero] using
        ((weightedPrimitiveMeshSum_tendsto hb hHc hbC T ω).sub_const (A ω)).norm)
  simpa only [integral_zero, A] using h

/-- Test-event convergence on the original sample space, with the event restriction
retained in the limiting integral. -/
theorem weightedPrimitiveMeshSum_tendsto_setIntegral {P : Measure Ω} [IsFiniteMeasure P]
    (hb : IsStronglyProgressive F b) (hHc : ∀ ω, Continuous (fun t => H t ω))
    (hHm : ∀ t, StronglyMeasurable (H t)) {Cb CH : ℝ}
    (hbC : ∀ t ω, ‖b t ω‖ ≤ Cb) (hHC : ∀ t ω, ‖H t ω‖ ≤ CH)
    (T : Time) (A : Set Ω) :
    Tendsto (fun n => ∫ ω in A, weightedPrimitiveMeshSum H b T n ω ∂P) atTop
      (𝓝 (∫ ω in A, timeIntegral (fun q => H q ω * b q ω) T ∂P)) :=
  tendsto_integral_of_dominated_convergence (fun _ => CH * Cb * (T : ℝ))
    (fun n => (stronglyMeasurable_weightedPrimitiveMeshSum hb hHm T n).aestronglyMeasurable)
    (integrable_const _)
    (fun n => Eventually.of_forall (norm_weightedPrimitiveMeshSum_le hb hbC hHC T n))
    (Eventually.of_forall (weightedPrimitiveMeshSum_tendsto hb hHc hbC T))

end Progressive

end LaguerrePolyaEvolutions
