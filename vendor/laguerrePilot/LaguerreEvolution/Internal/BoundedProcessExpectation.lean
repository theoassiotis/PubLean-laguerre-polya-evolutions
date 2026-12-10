module

public import LaguerreEvolution.Internal.UniformTimeWeightSum
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! Expectation/time interchange from bounded continuous paths and actual uniform
sums. No joint measurability or interchange hypothesis is imposed on raw paths. -/

public section

open Set Filter MeasureTheory
open scoped NNReal BigOperators Topology

namespace LaguerreGeneral.Internal

lemma uniformTimeWeightSum_norm_le {Ω : Type*} (H : ℝ≥0 → Ω → ℝ)
    (T C : ℝ≥0) (ω : Ω) (hb : ∀ t, ‖H t ω‖ ≤ (C : ℝ)) (n : ℕ) :
    ‖uniformTimeWeightSum H T n ω‖ ≤ (C : ℝ) * (T : ℝ) := by
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1), ‖H (uniformItoTime T n i) ω *
        ((uniformItoTime T n (i + 1) : ℝ) - uniformItoTime T n i)‖ := norm_sum_le ..
    _ ≤ ∑ i ∈ Finset.range (n + 1), (C : ℝ) *
        ((uniformItoTime T n (i + 1) : ℝ) - uniformItoTime T n i) := by
      apply Finset.sum_le_sum
      intro i _
      simp only [norm_mul, Real.norm_eq_abs]
      rw [abs_of_nonneg
        (sub_nonneg.mpr (show (uniformItoTime T n i : ℝ) ≤ uniformItoTime T n (i + 1) from uniformItoTime_mono T n i.le_succ))]
      exact mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using hb (uniformItoTime T n i))
        (sub_nonneg.mpr (uniformItoTime_mono T n i.le_succ))
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_range_sub (fun i => (uniformItoTime T n i : ℝ)) (n + 1)]
      simp only [uniformItoTime_last, uniformItoTime_zero, NNReal.coe_zero, sub_zero]

lemma bounded_process_expectation_continuous {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (H : ℝ≥0 → Ω → ℝ)
    (hm : ∀ t, AEStronglyMeasurable (H t) P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => H t ω)) (C : ℝ≥0)
    (hb : ∀ᵐ ω ∂P, ∀ t, ‖H t ω‖ ≤ (C : ℝ)) :
    Continuous (fun t => ∫ ω, H t ω ∂P) :=
  continuous_of_dominated hm (fun t => hb.mono fun _ h => h t) (integrable_const _) hc

lemma bounded_process_time_expectation {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (H : ℝ≥0 → Ω → ℝ)
    (hm : ∀ t, AEStronglyMeasurable (H t) P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => H t ω)) (C : ℝ≥0)
    (hb : ∀ᵐ ω ∂P, ∀ t, ‖H t ω‖ ≤ (C : ℝ)) (T : ℝ≥0) :
    Integrable (fun ω => ∫ s in Ioc (0 : ℝ) (T : ℝ), H s.toNNReal ω) P ∧
      (∫ ω, (∫ s in Ioc (0 : ℝ) (T : ℝ), H s.toNNReal ω) ∂P) =
        ∫ s in Ioc (0 : ℝ) (T : ℝ), (∫ ω, H s.toNNReal ω ∂P) := by
  have hi (t : ℝ≥0) : Integrable (H t) P :=
    (integrable_const (C : ℝ)).mono' (hm t) (hb.mono fun _ h => h t)
  have hSm (n : ℕ) : AEStronglyMeasurable (uniformTimeWeightSum H T n) P :=
    Finset.aestronglyMeasurable_fun_sum _ (fun i _ => (hm _).mul_const _)
  have hlim := uniformTimeWeightSum_tendsto_ae H T hc
  have hDm : AEStronglyMeasurable (fun ω => ∫ s in Ioc (0 : ℝ) (T : ℝ), H s.toNNReal ω) P :=
    aestronglyMeasurable_of_tendsto_ae atTop hSm hlim
  have hDb : ∀ᵐ ω ∂P, ‖∫ s in Ioc (0 : ℝ) (T : ℝ), H s.toNNReal ω‖ ≤ (C : ℝ) * (T : ℝ) := by
    filter_upwards [hb] with ω hω
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (s := Ioc (0 : ℝ) (T : ℝ)) (measure_Ioc_lt_top) (fun s _ => hω s.toNNReal)
    simpa only [Real.volume_real_Ioc_of_le T.coe_nonneg, sub_zero, mul_comm] using h
  refine ⟨(integrable_const ((C : ℝ) * (T : ℝ))).mono' hDm hDb, ?_⟩
  have hconv := tendsto_integral_of_dominated_convergence (fun _ : Ω => (C : ℝ) * (T : ℝ))
    hSm (integrable_const _) (fun n => hb.mono fun ω hω => uniformTimeWeightSum_norm_le H T C ω hω n) hlim
  let M : ℝ≥0 → Unit → ℝ := fun t _ => ∫ ω, H t ω ∂P
  have hMc : Continuous (fun t => M t ()) := bounded_process_expectation_continuous H hm hc C hb
  have hmean := uniformTimeWeightSum_tendsto M T () hMc
  have heq (n : ℕ) : (∫ ω, uniformTimeWeightSum H T n ω ∂P) = uniformTimeWeightSum M T n () := by
    change (∫ ω, ∑ i ∈ Finset.range (n + 1), H (uniformItoTime T n i) ω *
      ((uniformItoTime T n (i + 1) : ℝ) - uniformItoTime T n i) ∂P) = _
    rw [integral_finsetSum _ (fun i _ => (hi _).mul_const _)]
    simp only [integral_mul_const, uniformTimeWeightSum, M]
  simp only [heq] at hconv
  exact tendsto_nhds_unique hconv hmean

end LaguerreGeneral.Internal
