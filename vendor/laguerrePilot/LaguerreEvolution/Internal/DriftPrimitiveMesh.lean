module

public import LaguerreEvolution.Internal.UniformTimeWeightSum
public import LaguerreEvolution.Internal.TaylorMeshPathLimit
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! Actual locally time-integrable drift primitives: finite variation, vanishing
quadratic mesh sums and weighted increment sums. No stochastic estimate is assumed. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped NNReal BigOperators Topology

namespace LaguerreGeneral.Internal

noncomputable def timeIntegralPrimitive (a : ℝ → ℝ) (t : ℝ≥0) : ℝ :=
  ∫ s in Ioc (0 : ℝ) (t : ℝ), a s

lemma timeIntegralPrimitive_continuous (a : ℝ → ℝ)
    (ha : ∀ s t, IntervalIntegrable a volume s t) : Continuous (timeIntegralPrimitive a) := by
  have hc := intervalIntegral.continuous_primitive ha 0
  have he : timeIntegralPrimitive a = fun t : ℝ≥0 => ∫ s in (0 : ℝ)..(t : ℝ), a s := by
    funext t
    exact (intervalIntegral.integral_of_le t.coe_nonneg).symm
  rw [he]
  exact hc.comp NNReal.continuous_coe

lemma timeIntegralPrimitive_increment (a : ℝ → ℝ)
    (ha : ∀ s t, IntervalIntegrable a volume s t) (s t : ℝ≥0) (hst : s ≤ t) :
    timeIntegralPrimitive a t - timeIntegralPrimitive a s =
      ∫ r in Ioc (s : ℝ) (t : ℝ), a r := by
  simp only [timeIntegralPrimitive, ← intervalIntegral.integral_of_le s.coe_nonneg,
    ← intervalIntegral.integral_of_le t.coe_nonneg,
    ← intervalIntegral.integral_of_le (show (s : ℝ) ≤ (t : ℝ) from hst)]
  exact intervalIntegral.integral_interval_sub_left (ha 0 t) (ha 0 s)

lemma timeIntegralPrimitive_mesh_variation_le (a : ℝ → ℝ)
    (ha : ∀ s t, IntervalIntegrable a volume s t) (t : ℕ → ℝ≥0) (ht : Monotone t) (N : ℕ) :
    (∑ i ∈ Finset.range N, |timeIntegralPrimitive a (t (i + 1)) - timeIntegralPrimitive a (t i)|) ≤
      ∫ r in Ioc (t 0 : ℝ) (t N : ℝ), |a r| := by
  calc
    _ ≤ ∑ i ∈ Finset.range N, ∫ r in (t i : ℝ)..(t (i + 1) : ℝ), |a r| := by
      apply Finset.sum_le_sum
      intro i _
      rw [timeIntegralPrimitive_increment a ha _ _ (ht i.le_succ),
        ← intervalIntegral.integral_of_le (show (t i : ℝ) ≤ (t (i + 1) : ℝ) from ht i.le_succ)]
      exact intervalIntegral.abs_integral_le_integral_abs (ht i.le_succ)
    _ = _ := by
      have habs (s t : ℝ) : IntervalIntegrable (fun r => |a r|) volume s t := by
        simpa only [Real.norm_eq_abs] using (ha s t).norm
      rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun i => (t i : ℝ))
        (fun i _ => habs _ _)]
      exact intervalIntegral.integral_of_le (ht (Nat.zero_le N))

lemma timeIntegralPrimitive_uniform_quadratic_tendsto (a : ℝ → ℝ)
    (ha : ∀ s t, IntervalIntegrable a volume s t) (T : ℝ≥0) :
    Tendsto (fun n => ∑ i ∈ Finset.range (n + 1),
      (timeIntegralPrimitive a (uniformItoTime T n (i + 1)) -
        timeIntegralPrimitive a (uniformItoTime T n i)) ^ 2) atTop (nhds 0) := by
  let V : ℝ := ∫ r in Ioc (0 : ℝ) (T : ℝ), |a r|
  have hV : 0 ≤ V := integral_nonneg (fun _ => abs_nonneg _)
  have hv (n) : (∑ i ∈ Finset.range (n + 1),
      |timeIntegralPrimitive a (uniformItoTime T n (i + 1)) -
        timeIntegralPrimitive a (uniformItoTime T n i)|) ≤ V := by
    simpa only [uniformItoTime_zero, uniformItoTime_last, NNReal.coe_zero] using
      timeIntegralPrimitive_mesh_variation_le a ha (uniformItoTime T n) (uniformItoTime_mono T n) (n + 1)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hδ : 0 < ε / (2 * (V + 1)) := by positivity
  filter_upwards [uniformPathIncrements_eventually_small (fun t (_ : Unit) => timeIntegralPrimitive a t)
    T () (timeIntegralPrimitive_continuous a ha) (ε / (2 * (V + 1))) hδ] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1),
        (ε / (2 * (V + 1))) * |timeIntegralPrimitive a (uniformItoTime T n (i + 1)) -
          timeIntegralPrimitive a (uniformItoTime T n i)| := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := hn i (Finset.mem_range.mp hi)
      rw [Real.dist_eq, abs_sub_comm] at hi'
      rw [← sq_abs, pow_two]
      exact mul_le_mul_of_nonneg_right hi'.le (abs_nonneg _)
    _ = ε / (2 * (V + 1)) * ∑ i ∈ Finset.range (n + 1),
        |timeIntegralPrimitive a (uniformItoTime T n (i + 1)) -
          timeIntegralPrimitive a (uniformItoTime T n i)| := (Finset.mul_sum _ _ _).symm
    _ ≤ ε / (2 * (V + 1)) * V := mul_le_mul_of_nonneg_left (hv n) hδ.le
    _ < ε / (2 * (V + 1)) * (V + 1) := mul_lt_mul_of_pos_left (by linarith) hδ
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

lemma timeIntegralPrimitive_weightedSum_eq_integral (a : ℝ → ℝ)
    (ha : ∀ s t, IntervalIntegrable a volume s t) (L : ℝ≥0 → ℝ) (T : ℝ≥0) (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), L (uniformItoTime T n i) *
      (timeIntegralPrimitive a (uniformItoTime T n (i + 1)) -
        timeIntegralPrimitive a (uniformItoTime T n i))) =
      ∫ r : ℝ, predictableStepFunction (fun t (_ : Unit) => L t) T n (r, ()) * a r := by
  have hi (i) : Integrable ((Ioc (uniformItoTime T n i : ℝ) (uniformItoTime T n (i + 1) : ℝ)).indicator
      (fun r => L (uniformItoTime T n i) * a r)) volume := by
    apply (integrable_indicator_iff measurableSet_Ioc).mpr
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le
      (show (uniformItoTime T n i : ℝ) ≤ uniformItoTime T n (i + 1) from
        uniformItoTime_mono T n i.le_succ)).mp (ha _ _)).const_mul _
  have heq : (fun r => predictableStepFunction (fun t (_ : Unit) => L t) T n (r, ()) * a r) =
      fun r => ∑ i ∈ Finset.range (n + 1),
        (Ioc (uniformItoTime T n i : ℝ) (uniformItoTime T n (i + 1) : ℝ)).indicator
          (fun r => L (uniformItoTime T n i) * a r) r := by
    funext r
    simp only [predictableStepFunction, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hr : r ∈ Ioc (uniformItoTime T n i : ℝ) (uniformItoTime T n (i + 1) : ℝ)
    · simp only [indicator_of_mem hr]
    · simp only [indicator_of_notMem hr, zero_mul]
  rw [heq, integral_finsetSum _ (fun i _ => hi i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [timeIntegralPrimitive_increment a ha _ _ (uniformItoTime_mono T n i.le_succ),
    integral_indicator measurableSet_Ioc, integral_const_mul]

lemma timeIntegralPrimitive_weightedSum_tendsto (a : ℝ → ℝ)
    (ha : ∀ s t, IntervalIntegrable a volume s t) (L : ℝ≥0 → ℝ)
    (hL : Continuous L) (T : ℝ≥0) :
    Tendsto (fun n => ∑ i ∈ Finset.range (n + 1), L (uniformItoTime T n i) *
      (timeIntegralPrimitive a (uniformItoTime T n (i + 1)) -
        timeIntegralPrimitive a (uniformItoTime T n i))) atTop
      (nhds (∫ r in Ioc (0 : ℝ) (T : ℝ), L r.toNNReal * a r)) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn hL.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg (L 0)).trans (hC 0 ⟨le_rfl, bot_le⟩)
  let K : ℝ≥0 → Unit → ℝ := fun t _ => L (min t T)
  have hKc : Continuous (fun t => K t ()) := hL.comp (continuous_id.min continuous_const)
  have hKb (t) : ‖K t ()‖ ≤ ((⟨C, hC0⟩ : ℝ≥0) : ℝ) :=
    hC (min t T) ⟨bot_le, min_le_right _ _⟩
  have hai : IntegrableOn a (Ioc (0 : ℝ) (T : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp (ha 0 T)
  have hconv := tendsto_integral_of_dominated_convergence
    (μ := volume.restrict (Ioc (0 : ℝ) (T : ℝ))) (fun r => C * ‖a r‖)
    (F := fun n r => predictableStepFunction K T n (r, ()) * a r)
    (f := fun r => L r.toNNReal * a r)
    (fun n => (predictableStepFunction_fiber_integrable K T n ()).aestronglyMeasurable.restrict.mul
      hai.aestronglyMeasurable) (hai.norm.const_mul C) (fun n => by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hs := predictableStepFunction_bound K T ⟨C, hC0⟩ n (r, ()) hKb
      simp only [indicator_of_mem (show (r, ()) ∈ itoTimeWindow T from hr)] at hs
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have h := (predictableStepFunction_tendsto K T (r, ()) hKc).mul_const (a r)
      have hrT : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hr.2
      simpa only [horizonIntegrand, indicator_of_mem (show (r, ()) ∈ itoTimeWindow T from hr),
        K, min_eq_left hrT] using h)
  have heq (n) : (∫ r in Ioc (0 : ℝ) (T : ℝ), predictableStepFunction K T n (r, ()) * a r) =
      ∑ i ∈ Finset.range (n + 1), L (uniformItoTime T n i) *
        (timeIntegralPrimitive a (uniformItoTime T n (i + 1)) -
          timeIntegralPrimitive a (uniformItoTime T n i)) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun r hr => by
      rw [predictableStepFunction_outside K T n (r, ()) hr, zero_mul])]
    rw [← timeIntegralPrimitive_weightedSum_eq_integral a ha (fun t => K t ()) T n]
    apply Finset.sum_congr rfl
    intro i hi
    have hiT := uniformItoTime_le T n i (Finset.mem_range.mp hi).le
    simp only [K, min_eq_left hiT]
  simpa only [heq] using hconv

end LaguerreGeneral.Internal
