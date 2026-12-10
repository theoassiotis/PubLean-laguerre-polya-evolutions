module

public import InterlacingDiffusions.Stochastic.LocalItoChangeMeasure
public import InterlacingDiffusions.Stochastic.YamadaWatanabePrefixExtension

/-! The actual reflected prefix equation is preserved by a change of law
absolutely continuous with respect to the original law, provided the same
Brownian driver remains Brownian on the same filtration. This applies to the
independent Y-only h-change in Theorem 2.19 after its input contracts are supplied. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace InterlacingDiffusions.Stochastic

/-- Construct the reflected prefix data under the changed law. The actual
path, individual regulator functions, drift, noise and cutoff are retained;
the canonical stochastic integral under the new law is proved to agree. -/
def ReflectedPrefixEquation.changeMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {B : ℝ≥0 → Ω → ℝ} {hBP : IsBrownianReal B P}
    {ℱ : Filtration ℝ≥0 mΩ} {hBa : StronglyAdapted ℱ B}
    {hindP : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
    {σ b : ℝ → ℝ} {lower upper : Ω → C(ℝ≥0, ℝ)} {cutoff : Ω → ℝ≥0}
    (S : ReflectedPrefixEquation P B hBP ℱ hBa hindP σ b lower upper cutoff)
    (hBQ : IsBrownianReal B Q)
    (hindQ : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) Q)
    (hac : Q ≪ P) :
    ReflectedPrefixEquation Q B hBQ ℱ hBa hindQ σ b lower upper cutoff where
  path := S.path
  noise := S.noise
  drift := S.drift
  lowerPush := S.lowerPush
  upperPush := S.upperPush
  adapted := S.adapted
  continuous_path := hac.ae_le S.continuous_path
  continuous_lower := hac.ae_le S.continuous_lower
  continuous_upper := hac.ae_le S.continuous_upper
  lower_zero := hac.ae_le S.lower_zero
  upper_zero := hac.ae_le S.upper_zero
  regulator_adapted := S.regulator_adapted
  lower_bound := hac.ae_le S.lower_bound
  upper_bound := hac.ae_le S.upper_bound
  lower_contact := hac.ae_le S.lower_contact
  upper_contact := hac.ae_le S.upper_contact
  noise_adapted := S.noise_adapted
  noise_continuous := hac.ae_le S.noise_continuous
  drift_adapted := S.drift_adapted
  drift_continuous := hac.ae_le S.drift_continuous
  drift_integrable := hac.ae_le S.drift_integrable
  noise_prefix := hac.ae_le S.noise_prefix
  drift_prefix := hac.ae_le S.drift_prefix
  integral_equation := by
    have hi := continuousLocalIto_absolutelyContinuous_agreement hBP hBQ ℱ hBa hindP hindQ
      hac S.noise S.noise_adapted S.noise_continuous
    filter_upwards [hac.ae_le S.integral_equation, hi] with ω he hiω T hT
    exact (he T hT).trans (hiω T)

end InterlacingDiffusions.Stochastic
