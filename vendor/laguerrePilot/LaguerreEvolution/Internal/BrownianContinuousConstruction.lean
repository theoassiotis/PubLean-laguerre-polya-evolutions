module

public import LaguerreEvolution.Internal.BrownianContinuousModification
public import LaguerreEvolution.Internal.ScalarBrownianConstructionDyadic
public import LaguerreEvolution.Internal.ScalarBrownianConstructionContinuity

/-! Actual continuous scalar modifications of pre-Brownian processes. -/
@[expose] public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal BigOperators
namespace LaguerreGeneral.Internal

/-- Fourth Gaussian moments produce a continuous measurable modification of any
pre-Brownian process with measurable coordinates. -/
theorem exists_brownian_continuous_modification_of_measurable
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t)) :
    ∃ W : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (W t)) ∧ IsBrownianReal W P ∧
      ∀ t, W t =ᵐ[P] B t := by
  let : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hb : ∀ᵐ ω ∂P, ∀ N : ℕ, ∀ᶠ n in atTop, ∀ j, j < N*2^n →
      ‖B (brownianDyadicGrid n (j+1)) ω-B (brownianDyadicGrid n j) ω‖ ≤ (7/8 : ℝ)^n :=
    (ScalarBrownianConstruction.ae_dyadic_increments_eventually_small hB).mono
      fun ω hω N => (hω N).mono fun n hn j hj => (hn j hj).le
  have hp (t : ℝ≥0) : TendstoInMeasure P (fun n => B (brownianDyadicLeft n t)) atTop (B t) :=
    ScalarBrownianConstruction.tendstoInMeasure_of_tendsto_time hB _ t
      (brownianDyadicLeft_tendsto t)
  have heq := brownianContinuousModification_ae_eq B hm hb hp
  refine ⟨brownianContinuousModification B, brownianContinuousModification_measurable B hm,
    ⟨hB.congr (fun t => (heq t).symm), brownianContinuousModification_continuous_paths B hb⟩,
    heq⟩

/-- Every pre-Brownian process has a measurable continuous modification, with no
continuity or modification-existence premise. -/
theorem exists_brownian_continuous_modification
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) :
    ∃ W : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (W t)) ∧ IsBrownianReal W P ∧
      ∀ t, W t =ᵐ[P] B t := by
  obtain ⟨W, hm, hW, heq⟩ := exists_brownian_continuous_modification_of_measurable
    (ScalarBrownianConstruction.isPreBrownianReal_measurableVersion hB)
    (ScalarBrownianConstruction.measurable_measurableVersion hB)
  exact ⟨W, hm, hW, fun t => (heq t).trans
    (ScalarBrownianConstruction.ae_eq_measurableVersion hB t).symm⟩

end LaguerreGeneral.Internal
