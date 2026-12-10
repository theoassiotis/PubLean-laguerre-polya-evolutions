module

public import LaguerreEvolution.Internal.PicardContinuousConstruction
public import LaguerreEvolution.Internal.DominatedItoTerminalLimit
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! Actual cutoff equality and drift convergence on the constructed horizon. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace LaguerreGeneral.Internal

lemma horizonIntegrand_freeze {Ω : Type*} (K : ℝ≥0 → Ω → ℝ)
    (T S : ℝ≥0) (hS : S ≤ T) :
    horizonIntegrand (fun t ω => K (min t T) ω) S = horizonIntegrand K S := by
  funext z
  by_cases hz : z ∈ itoTimeWindow S
  · have hs : z.1.toNNReal ≤ T :=
      (Real.toNNReal_le_iff_le_coe.mpr hz.2).trans hS
    simp only [horizonIntegrand, indicator_of_mem hz, min_eq_left hs]
  · simp only [horizonIntegrand, indicator_of_notMem hz]

lemma bounded_picard_drift_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (b : ℝ → ℝ) (hb : Continuous b) (C : ℝ≥0) (hbound : ∀ z, ‖b z‖ ≤ (C : ℝ))
    (X : ℕ → ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (hc : ∀ n, ∀ᵐ ω ∂P, Continuous (fun t => X n t ω))
    (hlim : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n => X n (min t T) ω) atTop (𝓝 (Y t ω))) :
    ∀ᵐ ω ∂P, ∀ S ≤ T,
      Tendsto (fun n => ∫ r in Ioc (0 : ℝ) (S : ℝ), b (X n r.toNNReal ω)) atTop
        (𝓝 (∫ r in Ioc (0 : ℝ) (S : ℝ), b (Y r.toNNReal ω))) := by
  filter_upwards [ae_all_iff.mpr hc, hlim] with ω hcω hl S hS
  apply tendsto_integral_of_dominated_convergence (fun _ => (C : ℝ))
    (fun n => ((hb.comp (hcω n)).comp continuous_real_toNNReal).aestronglyMeasurable)
    (integrable_const _)
  · exact fun _ => Eventually.of_forall fun _ => hbound _
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hs : r.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans hS
    have h := (hb.tendsto (Y r.toNNReal ω)).comp (hl r.toNNReal)
    simpa only [min_eq_left hs, Function.comp_def] using h

end LaguerreGeneral.Internal
