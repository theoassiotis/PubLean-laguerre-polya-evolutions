module

public import LaguerreEvolution.Internal.CountableStoppedIto
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.Tactic

/-! Uniform integrability and actual random-time limits obtained from bounded
countable-range stopping times. No usual-condition assumption is added. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace LaguerreGeneral.Internal

lemma bounded_countable_stopped_memLp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ)
    (hm : Martingale M ℱ P) (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ)
    (T : ℝ≥0) (hT : ∀ ω, τ ω ≤ T) (hcount : (Set.range τ).Countable)
    (h2 : MemLp (M T) 2 P) : MemLp (stoppedValue M τ) 2 P := by
  have he := hm.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range hτ hT hcount
  exact (memLp_congr_ae he).mpr (h2.condExp (by norm_num))

lemma bounded_countable_stopped_square_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ)
    (hm : Martingale M ℱ P) (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ)
    (T : ℝ≥0) (hT : ∀ ω, τ ω ≤ T) (hcount : (Set.range τ).Countable)
    (h2 : MemLp (M T) 2 P) :
    (∫ ω, stoppedValue M τ ω ^ 2 ∂P) ≤ ∫ ω, M T ω ^ 2 ∂P := by
  have he := hm.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range hτ hT hcount
  rw [integral_congr_ae (he.mono fun _ h => congrArg (fun x : ℝ => x ^ 2) h)]
  have hi : Integrable (fun ω => ‖M T ω‖ ^ (2 : ℝ)) P := by
    simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using h2.integrable_sq
  simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using
    (integral_norm_condExp_rpow_le (m := hτ.measurableSpace) (by norm_num : (1 : ℝ) ≤ 2) hi)

lemma bounded_countable_stopped_uniformIntegrable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (M : ℝ≥0 → Ω → ℝ) (hm : Martingale M ℱ P)
    (τ : ℕ → Ω → WithTop ℝ≥0) (hτ : ∀ k, IsStoppingTime ℱ (τ k))
    (T : ℝ≥0) (hT : ∀ k ω, τ k ω ≤ T) (hcount : ∀ k, (Set.range (τ k)).Countable) :
    UniformIntegrable (fun k => stoppedValue M (τ k)) 1 P := by
  have hu := (hm.integrable T).uniformIntegrable_condExp
    (fun k => (hτ k).measurableSpace_le_of_le (hT k))
  exact hu.ae_eq fun k =>
    (hm.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range (hτ k) (hT k) (hcount k)).symm

lemma bounded_countable_stopped_limit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (M : ℝ≥0 → Ω → ℝ) (hm : Martingale M ℱ P)
    (τ : ℕ → Ω → WithTop ℝ≥0) (hτ : ∀ k, IsStoppingTime ℱ (τ k))
    (T : ℝ≥0) (hT : ∀ k ω, τ k ω ≤ T) (hcount : ∀ k, (Set.range (τ k)).Countable)
    (Z : Ω → ℝ)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun k => stoppedValue M (τ k) ω) atTop (𝓝 (Z ω))) :
    Integrable Z P ∧
      Tendsto (fun k => eLpNorm (stoppedValue M (τ k) - Z) 1 P) atTop (𝓝 0) ∧
      (∫ ω, Z ω ∂P) = ∫ ω, M T ω ∂P := by
  have hu := bounded_countable_stopped_uniformIntegrable ℱ M hm τ hτ T hT hcount
  have hz := hu.integrable_of_ae_tendsto hlim
  have hl := tendsto_Lp_finite_of_tendsto_ae (by norm_num : (1 : ℝ≥0∞) ≤ 1)
    (by norm_num : (1 : ℝ≥0∞) ≠ ∞) (fun k => hu.aestronglyMeasurable k)
    (memLp_one_iff_integrable.mpr hz) hu.1 hlim
  refine ⟨hz, hl, ?_⟩
  have hi := tendsto_integral_of_L1' Z (Eventually.of_forall fun k =>
    bounded_countable_stopped_integrable ℱ M hm (τ k) (hτ k) T (hT k) (hcount k)) hl
  have he (k) : (∫ ω, stoppedValue M (τ k) ω ∂P) = ∫ ω, M T ω ∂P := by
    rw [integral_congr_ae (hm.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range
      (hτ k) (hT k) (hcount k)), integral_condExp ((hτ k).measurableSpace_le_of_le (hT k))]
  simp_rw [he] at hi
  exact (tendsto_nhds_unique tendsto_const_nhds hi).symm

lemma continuous_martingale_bounded_time_limit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (M : ℝ≥0 → Ω → ℝ) (hm : Martingale M ℱ P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (τ : ℕ → Ω → WithTop ℝ≥0) (hτ : ∀ k, IsStoppingTime ℱ (τ k))
    (T : ℝ≥0) (hT : ∀ k ω, τ k ω ≤ T) (hcount : ∀ k, (Set.range (τ k)).Countable)
    (ρ : Ω → ℝ≥0)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun k => (τ k ω).untopA) atTop (𝓝 (ρ ω))) :
    Integrable (fun ω => M (ρ ω) ω) P ∧
      Tendsto (fun k => eLpNorm (stoppedValue M (τ k) - (fun ω => M (ρ ω) ω)) 1 P)
        atTop (𝓝 0) ∧
      (∫ ω, M (ρ ω) ω ∂P) = ∫ ω, M T ω ∂P := by
  apply bounded_countable_stopped_limit ℱ M hm τ hτ T hT hcount
  filter_upwards [hc, hlim] with ω hω hl
  exact (hω.tendsto (ρ ω)).comp hl

end LaguerreGeneral.Internal
