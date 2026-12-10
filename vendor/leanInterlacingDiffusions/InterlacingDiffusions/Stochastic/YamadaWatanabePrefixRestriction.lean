module

public import InterlacingDiffusions.Stochastic.YamadaWatanabePrefixExtension
import Mathlib.Tactic

/-! Restrict actual prefix SDE data and reframe walls that agree on the
smaller prefix. Actual paths, coefficient processes and regulators are retained. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal
namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P}
  {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {σ b : ℝ → ℝ} {lower upper : Ω → C(ℝ≥0, ℝ)} {cutoff : Ω → ℝ≥0}

/-- The same actual path/noise/drift/pushes solve the equation on any smaller
prefix. Reframed walls need agree only on that prefix; actual contact measures
are transported by restriction to the smaller interval. -/
def ReflectedPrefixEquation.restrictPrefix
    (S : ReflectedPrefixEquation P B hB ℱ hBa hind σ b lower upper cutoff)
    (cutoff' : Ω → ℝ≥0) (hcut : ∀ᵐ ω ∂P, cutoff' ω ≤ cutoff ω)
    (lower' upper' : Ω → C(ℝ≥0, ℝ))
    (hL : ∀ᵐ ω ∂P, ∀ t, t ≤ cutoff' ω → lower ω t = lower' ω t)
    (hU : ∀ᵐ ω ∂P, ∀ t, t ≤ cutoff' ω → upper ω t = upper' ω t) :
    ReflectedPrefixEquation P B hB ℱ hBa hind σ b lower' upper' cutoff' where
  path := S.path
  noise := S.noise
  drift := S.drift
  lowerPush := S.lowerPush
  upperPush := S.upperPush
  adapted := S.adapted
  continuous_path := S.continuous_path
  continuous_lower := S.continuous_lower
  continuous_upper := S.continuous_upper
  lower_zero := S.lower_zero
  upper_zero := S.upper_zero
  regulator_adapted := S.regulator_adapted
  lower_bound := by
    filter_upwards [S.lower_bound, hcut, hL] with ω h hc he t ht
    rw [← he t ht]
    exact h t (ht.trans hc)
  upper_bound := by
    filter_upwards [S.upper_bound, hcut, hU] with ω h hc he t ht
    rw [← he t ht]
    exact h t (ht.trans hc)
  lower_contact := by
    filter_upwards [S.lower_contact, hcut, hL] with ω h hc he
    have h' := ae_restrict_of_ae_restrict_of_subset (Iic_subset_Iic.mpr hc) h
    filter_upwards [h', ae_restrict_mem measurableSet_Iic] with t ht hmem
    exact ht.trans (he t hmem)
  upper_contact := by
    filter_upwards [S.upper_contact, hcut, hU] with ω h hc he
    have h' := ae_restrict_of_ae_restrict_of_subset (Iic_subset_Iic.mpr hc) h
    filter_upwards [h', ae_restrict_mem measurableSet_Iic] with t ht hmem
    exact ht.trans (he t hmem)
  noise_adapted := S.noise_adapted
  noise_continuous := S.noise_continuous
  drift_adapted := S.drift_adapted
  drift_continuous := S.drift_continuous
  drift_integrable := S.drift_integrable
  noise_prefix := by
    filter_upwards [S.noise_prefix, hcut] with ω h hc t ht
    exact h t (ht.trans hc)
  drift_prefix := by
    filter_upwards [S.drift_prefix, hcut] with ω h hc t ht
    exact h t (ht.trans hc)
  integral_equation := by
    filter_upwards [S.integral_equation, hcut] with ω h hc t ht
    exact h t (ht.trans hc)

end InterlacingDiffusions.Stochastic
