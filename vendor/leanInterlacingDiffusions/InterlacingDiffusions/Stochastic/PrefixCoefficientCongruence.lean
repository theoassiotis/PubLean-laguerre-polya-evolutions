module

public import InterlacingDiffusions.Stochastic.ReflectedYWLifetimeData

/-! Coefficient changes preserve actual reflected processes when the original
and new coefficients agree along the actual path through each prefix. -/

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
  {σ b : ℝ → ℝ} {l u : Ω → C(ℝ≥0, ℝ)} {cutoff : Ω → ℝ≥0}

/-- Retain the actual path, pushes, coefficient processes and stochastic
integral. Only the two coefficient identifications on the prefix change. -/
def ReflectedPrefixEquation.congrCoefficients
    (S : ReflectedPrefixEquation P B hB ℱ hBa hind σ b l u cutoff)
    (σ' b' : ℝ → ℝ)
    (hσ : ∀ᵐ ω ∂P, ∀ t, t ≤ cutoff ω → σ (S.path t ω) = σ' (S.path t ω))
    (hb : ∀ᵐ ω ∂P, ∀ t, t ≤ cutoff ω → b (S.path t ω) = b' (S.path t ω)) :
    ReflectedPrefixEquation P B hB ℱ hBa hind σ' b' l u cutoff where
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
  lower_bound := S.lower_bound
  upper_bound := S.upper_bound
  lower_contact := S.lower_contact
  upper_contact := S.upper_contact
  noise_adapted := S.noise_adapted
  noise_continuous := S.noise_continuous
  drift_adapted := S.drift_adapted
  drift_continuous := S.drift_continuous
  drift_integrable := S.drift_integrable
  noise_prefix := by
    filter_upwards [S.noise_prefix, hσ] with ω hp he t ht
    exact (hp t ht).trans (he t ht)
  drift_prefix := by
    filter_upwards [S.drift_prefix, hb] with ω hp he t ht
    exact (hp t ht).trans (he t ht)
  integral_equation := S.integral_equation

/-- Change the coefficients along every actual lifetime prefix without
changing the already constructed path, net or individual local pushes. -/
def ReflectedYWLifetimeSolution.congrCoefficients {M : ℝ≥0} {ξ : Ω → ℝ}
    (S : ReflectedYWLifetimeSolution P B hB ℱ hBa hind σ b M ξ l u)
    (σ' b' : ℝ → ℝ)
    (hσ : ∀ n, ∀ᵐ ω ∂P, ∀ t, t ≤ ywLifetimeClock l u M n ω →
      σ ((S.prefix_data n).path t ω) = σ' ((S.prefix_data n).path t ω))
    (hb : ∀ n, ∀ᵐ ω ∂P, ∀ t, t ≤ ywLifetimeClock l u M n ω →
      b ((S.prefix_data n).path t ω) = b' ((S.prefix_data n).path t ω)) :
    ReflectedYWLifetimeSolution P B hB ℱ hBa hind σ' b' M ξ l u where
  path := S.path
  lowerPush := S.lowerPush
  upperPush := S.upperPush
  adapted := S.adapted
  net_adapted := S.net_adapted
  initial := S.initial
  lower_zero := S.lower_zero
  upper_zero := S.upper_zero
  prefix_data := fun n => (S.prefix_data n).congrCoefficients σ' b' (hσ n) (hb n)
  path_agreement := S.path_agreement
  lower_agreement := S.lower_agreement
  upper_agreement := S.upper_agreement

end InterlacingDiffusions.Stochastic
