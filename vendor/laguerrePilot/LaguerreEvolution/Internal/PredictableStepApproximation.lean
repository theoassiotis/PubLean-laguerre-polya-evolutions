module

public import LaguerreEvolution.Internal.ItoL2Process
public import Mathlib.Order.Interval.Set.Union
import Mathlib.Tactic

/-! Literal left-endpoint step approximations on a finite uniform time mesh. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

namespace LaguerreGeneral.Internal

noncomputable def uniformItoTime (T : ℝ≥0) (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) * T / (n + 1)

lemma uniformItoTime_zero (T : ℝ≥0) (n : ℕ) : uniformItoTime T n 0 = 0 := by
  simp only [uniformItoTime, Nat.cast_zero, zero_mul, zero_div]

lemma uniformItoTime_last (T : ℝ≥0) (n : ℕ) : uniformItoTime T n (n + 1) = T := by
  simp only [uniformItoTime, Nat.cast_add, Nat.cast_one, mul_div_cancel_left₀ T (by positivity : (n : ℝ≥0) + 1 ≠ 0)]

lemma uniformItoTime_mono (T : ℝ≥0) (n : ℕ) : Monotone (uniformItoTime T n) := by
  intro i j hij
  unfold uniformItoTime
  gcongr

lemma uniformItoTime_le (T : ℝ≥0) (n k : ℕ) (hk : k ≤ n + 1) : uniformItoTime T n k ≤ T := by
  calc
    _ ≤ uniformItoTime T n (n + 1) := uniformItoTime_mono T n hk
    _ = T := uniformItoTime_last T n

lemma uniformItoTime_next (T : ℝ≥0) (n k : ℕ) :
    (uniformItoTime T n (k + 1) : ℝ) = (uniformItoTime T n k : ℝ) + (T : ℝ) / (n + 1) := by
  simp only [uniformItoTime, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast,
    NNReal.coe_add, NNReal.coe_one, Nat.cast_add, Nat.cast_one]
  ring

lemma uniformItoTime_cover (T : ℝ≥0) (n : ℕ) {s : ℝ} (hs : s ∈ Ioc 0 (T : ℝ)) :
    ∃ k ∈ Finset.range (n + 1),
      s ∈ Ioc (uniformItoTime T n k : ℝ) (uniformItoTime T n (k + 1) : ℝ) := by
  have h := Ioc_subset_biUnion_Ioc (n + 1) (fun k => (uniformItoTime T n k : ℝ))
  have hs' : s ∈ Ioc (uniformItoTime T n 0 : ℝ) (uniformItoTime T n (n + 1) : ℝ) := by
    simpa only [uniformItoTime_zero, uniformItoTime_last, NNReal.coe_zero] using hs
  simpa only [mem_iUnion, exists_prop] using h hs'

noncomputable def predictableStepFunction {Ω : Type*} (H : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (n : ℕ) : ℝ × Ω → ℝ := fun z =>
  ∑ k ∈ Finset.range (n + 1),
    (Ioc (uniformItoTime T n k : ℝ) (uniformItoTime T n (k + 1) : ℝ)).indicator
      (fun _ => H (uniformItoTime T n k) z.2) z.1

lemma predictableStepFunction_at_interval {Ω : Type*} (H : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (n k : ℕ) (hk : k ∈ Finset.range (n + 1)) (z : ℝ × Ω)
    (hz : z.1 ∈ Ioc (uniformItoTime T n k : ℝ) (uniformItoTime T n (k + 1) : ℝ)) :
    predictableStepFunction H T n z = H (uniformItoTime T n k) z.2 := by
  classical
  unfold predictableStepFunction
  rw [Finset.sum_eq_single k]
  · exact indicator_of_mem hz _
  · intro j _ hji
    apply indicator_of_notMem
    rintro ⟨hjleft, hjright⟩
    rcases lt_or_gt_of_ne hji with hjk | hkj
    · have hle : (uniformItoTime T n (j + 1) : ℝ) ≤ (uniformItoTime T n k : ℝ) :=
        uniformItoTime_mono T n (Nat.succ_le_of_lt hjk)
      exact (not_lt_of_ge (hjright.trans hle)) hz.1
    · have hle : (uniformItoTime T n (k + 1) : ℝ) ≤ (uniformItoTime T n j : ℝ) :=
        uniformItoTime_mono T n (Nat.succ_le_of_lt hkj)
      exact (not_lt_of_ge (hz.2.trans hle)) hjleft
  · exact fun h => False.elim (h hk)

lemma predictableStepFunction_outside {Ω : Type*} (H : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (n : ℕ) (z : ℝ × Ω) (hz : z.1 ∉ Ioc 0 (T : ℝ)) :
    predictableStepFunction H T n z = 0 := by
  apply Finset.sum_eq_zero
  intro k hk
  apply indicator_of_notMem
  rintro ⟨hleft, hright⟩
  apply hz
  exact ⟨lt_of_le_of_lt (uniformItoTime T n k).coe_nonneg hleft,
    hright.trans (uniformItoTime_le T n (k + 1) (Finset.mem_range.mp hk))⟩

noncomputable def horizonIntegrand {Ω : Type*} (H : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) : ℝ × Ω → ℝ :=
  (itoTimeWindow T).indicator (fun z => H z.1.toNNReal z.2)

lemma predictableStepFunction_bound {Ω : Type*} (H : ℝ≥0 → Ω → ℝ)
    (T C : ℝ≥0) (n : ℕ) (z : ℝ × Ω) (hbound : ∀ t, ‖H t z.2‖ ≤ (C : ℝ)) :
    ‖predictableStepFunction H T n z‖ ≤
      (itoTimeWindow T).indicator (fun _ => (C : ℝ)) z := by
  by_cases hz : z.1 ∈ Ioc 0 (T : ℝ)
  · obtain ⟨k, hk, hzk⟩ := uniformItoTime_cover T n hz
    rw [predictableStepFunction_at_interval H T n k hk z hzk,
      indicator_of_mem (show z ∈ itoTimeWindow T from hz)]
    exact hbound _
  · rw [predictableStepFunction_outside H T n z hz,
      indicator_of_notMem (show z ∉ itoTimeWindow T from hz), norm_zero]

lemma predictableStepFunction_tendsto {Ω : Type*} (H : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (z : ℝ × Ω) (hcont : Continuous (fun t => H t z.2)) :
    Tendsto (fun n => predictableStepFunction H T n z) atTop (nhds (horizonIntegrand H T z)) := by
  by_cases hz : z.1 ∈ Ioc 0 (T : ℝ)
  · have hc (n) := uniformItoTime_cover T n hz
    choose k hk hzk using hc
    have hstart : Tendsto (fun n => (uniformItoTime T n (k n) : ℝ)) atTop (nhds z.1) := by
      have hwidth : Tendsto (fun n : ℕ => (T : ℝ) / (n + 1)) atTop (nhds 0) := by
        exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop (1 : ℝ)
          tendsto_natCast_atTop_atTop)
      have hdiff : Tendsto (fun n => (uniformItoTime T n (k n) : ℝ) - z.1) atTop (nhds 0) := by
        apply squeeze_zero_norm' ?_ hwidth
        filter_upwards with n
        rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (hzk n).1.le), neg_sub]
        have h := (hzk n).2
        rw [uniformItoTime_next] at h
        linarith only [h]
      convert hdiff.add_const z.1 using 1 <;> simp only [sub_add_cancel, zero_add]
    have hnn : Tendsto (fun n => uniformItoTime T n (k n)) atTop (nhds z.1.toNNReal) := by
      have h := continuous_real_toNNReal.continuousAt.tendsto.comp hstart
      change Tendsto (fun n => Real.toNNReal (uniformItoTime T n (k n) : ℝ)) atTop
        (nhds z.1.toNNReal) at h
      simpa only [Real.toNNReal_coe] using h
    have hout := (hcont.tendsto z.1.toNNReal).comp hnn
    rw [horizonIntegrand, indicator_of_mem (show z ∈ itoTimeWindow T from hz)]
    exact hout.congr' (Filter.Eventually.of_forall fun n =>
      (predictableStepFunction_at_interval H T n (k n) (hk n) z (hzk n)).symm)
  · have heq : horizonIntegrand H T z = 0 :=
      indicator_of_notMem (show z ∉ itoTimeWindow T from hz) _
    rw [heq]
    exact tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n =>
      (predictableStepFunction_outside H T n z hz).symm)

end LaguerreGeneral.Internal
