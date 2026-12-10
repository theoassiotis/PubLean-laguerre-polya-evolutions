module

public import LaguerreEvolution.Internal.LocallyBoundedItoIntegral
public import Mathlib.Probability.Martingale.OptionalSampling
import Mathlib.Tactic

/-! Optional sampling for the actual global integral at bounded stopping times
with countable range. No random-cutoff integral identity is asserted. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace LaguerreGeneral.Internal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

lemma bounded_countable_stopped_integrable (ℱ : Filtration ℝ≥0 mΩ) (I : ℝ≥0 → Ω → ℝ)
    (hm : Martingale I ℱ P) (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ)
    (T : ℝ≥0) (hT : ∀ ω, τ ω ≤ T) (hcount : (Set.range τ).Countable) :
    Integrable (stoppedValue I τ) P := by
  have h := hm.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range hτ hT hcount
  exact integrable_condExp.congr h.symm

lemma global_ito_bounded_countable_stopped_mean_zero {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted ℱ K)
    (hp : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) (C : ℕ → ℝ≥0)
    (hb : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ t ≤ (n : ℝ≥0), ‖K t ω‖ ≤ (C n : ℝ))
    (I : ℝ≥0 → Ω → ℝ) (hm : Martingale I ℱ P)
    (hI : ∀ (n : ℕ) (t : ℝ≥0), t ≤ (n : ℝ≥0) → I t =ᵐ[P]
      itoL2Value hB.toIsPreBrownianReal ℱ hBa hind t (horizonAdaptedInput ℱ K ha hp (C n) n (hb n)))
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ) (T : ℝ≥0)
    (hT : ∀ ω, τ ω ≤ T) (hcount : (Set.range τ).Countable) :
    (∫ ω, stoppedValue I τ ω ∂P) = 0 := by
  have h := hm.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range hτ hT hcount
  rw [integral_congr_ae h, integral_condExp (hτ.measurableSpace_le_of_le hT)]
  exact (global_locally_bounded_ito_moments hB ℱ hBa hind K ha hp C hb I hI T).1

end LaguerreGeneral.Internal
