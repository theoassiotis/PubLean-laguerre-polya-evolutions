module

public import LaguerreEvolution.Internal.PredictableStepApproximation
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-! Actual deterministic time-weight sums converge on each continuous path. -/

@[expose] public section

open Set MeasureTheory Filter
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

noncomputable def uniformTimeWeightSum {Ω : Type*} (H : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (n : ℕ) : Ω → ℝ := fun ω =>
  ∑ i ∈ Finset.range (n + 1), H (uniformItoTime T n i) ω *
    ((uniformItoTime T n (i + 1) : ℝ) - uniformItoTime T n i)

lemma predictableStepFunction_fiber_integrable {Ω : Type*} (H : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    Integrable (fun s : ℝ => predictableStepFunction H T n (s, ω)) volume := by
  change Integrable (fun s : ℝ => ∑ i ∈ Finset.range (n + 1),
    (Ioc (uniformItoTime T n i : ℝ) (uniformItoTime T n (i + 1) : ℝ)).indicator
      (fun _ => H (uniformItoTime T n i) ω) s) volume
  apply integrable_finsetSum
  intro i _
  exact (integrable_indicator_iff measurableSet_Ioc).mpr
    (integrableOn_const (C := H (uniformItoTime T n i) ω)
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))

lemma predictableStepFunction_fiber_integral {Ω : Type*} (H : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    (∫ s : ℝ, predictableStepFunction H T n (s, ω)) = uniformTimeWeightSum H T n ω := by
  change (∫ s : ℝ, ∑ i ∈ Finset.range (n + 1),
    (Ioc (uniformItoTime T n i : ℝ) (uniformItoTime T n (i + 1) : ℝ)).indicator
      (fun _ => H (uniformItoTime T n i) ω) s) = _
  rw [integral_finsetSum _ (fun i _ =>
    (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_indicator_const _ measurableSet_Ioc,
    Real.volume_real_Ioc_of_le (show (uniformItoTime T n i : ℝ) ≤ uniformItoTime T n (i + 1) from
      uniformItoTime_mono T n i.le_succ), smul_eq_mul, mul_comm]

lemma uniformTimeWeightSum_tendsto_of_bound {Ω : Type*} (H : ℝ≥0 → Ω → ℝ)
    (T C : ℝ≥0) (ω : Ω) (hc : Continuous (fun t => H t ω))
    (hb : ∀ t, ‖H t ω‖ ≤ (C : ℝ)) :
    Tendsto (fun n => uniformTimeWeightSum H T n ω) atTop
      (nhds (∫ s in Ioc (0 : ℝ) (T : ℝ), H s.toNNReal ω)) := by
  have hi (n) := predictableStepFunction_fiber_integrable H T n ω
  have hbint : Integrable ((Ioc (0 : ℝ) (T : ℝ)).indicator (fun _ => (C : ℝ))) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
  have h := tendsto_integral_of_dominated_convergence
    ((Ioc (0 : ℝ) (T : ℝ)).indicator (fun _ => (C : ℝ)))
    (fun n => (hi n).aestronglyMeasurable) hbint
    (fun n => Filter.Eventually.of_forall (fun s => predictableStepFunction_bound H T C n (s, ω) hb))
    (Filter.Eventually.of_forall (fun s => predictableStepFunction_tendsto H T (s, ω) hc))
  have heq : (fun s : ℝ => horizonIntegrand H T (s, ω)) =
      (Ioc (0 : ℝ) (T : ℝ)).indicator (fun s => H s.toNNReal ω) := rfl
  simp only [predictableStepFunction_fiber_integral, heq, integral_indicator measurableSet_Ioc] at h
  exact h

lemma uniformTimeWeightSum_tendsto {Ω : Type*} (H : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (ω : Ω) (hc : Continuous (fun t => H t ω)) :
    Tendsto (fun n => uniformTimeWeightSum H T n ω) atTop
      (nhds (∫ s in Ioc (0 : ℝ) (T : ℝ), H s.toNNReal ω)) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn hc.continuousOn
  let K : ℝ≥0 → Ω → ℝ := fun t ω => H (min t T) ω
  have hcb : 0 ≤ C := (norm_nonneg (H 0 ω)).trans (hC 0 ⟨le_rfl, bot_le⟩)
  have hk : Continuous (fun t => K t ω) := hc.comp (continuous_id.min continuous_const)
  have hkb (t) : ‖K t ω‖ ≤ ((⟨C, hcb⟩ : ℝ≥0) : ℝ) :=
    hC (min t T) ⟨bot_le, min_le_right t T⟩
  have h := uniformTimeWeightSum_tendsto_of_bound K T ⟨C, hcb⟩ ω hk hkb
  have hsum (n) : uniformTimeWeightSum K T n ω = uniformTimeWeightSum H T n ω := by
    apply Finset.sum_congr rfl
    intro i hi
    have hle := uniformItoTime_le T n i (Nat.le_of_lt (Finset.mem_range.mp hi))
    simp only [K, min_eq_left hle]
  have hint : (∫ s in Ioc (0 : ℝ) (T : ℝ), K s.toNNReal ω) =
      ∫ s in Ioc (0 : ℝ) (T : ℝ), H s.toNNReal ω := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    have hle : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
    simp only [K, min_eq_left hle]
  simpa only [hsum, hint] using h

lemma uniformTimeWeightSum_tendsto_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (H : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (hc : ∀ᵐ ω ∂P, Continuous (fun t => H t ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun n => uniformTimeWeightSum H T n ω) atTop
      (nhds (∫ s in Ioc (0 : ℝ) (T : ℝ), H s.toNNReal ω)) :=
  hc.mono fun ω hω => uniformTimeWeightSum_tendsto H T ω hω

end LaguerreGeneral.Internal
