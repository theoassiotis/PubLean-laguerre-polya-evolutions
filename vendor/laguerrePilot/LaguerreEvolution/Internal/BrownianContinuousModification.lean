module

public import LaguerreEvolution.Internal.BrownianContinuousDyadic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Tactic

@[expose] public section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal BigOperators
namespace LaguerreGeneral.Internal

/-- A measurable candidate obtained by taking scalar limsups of dyadic step approximations. -/
noncomputable def brownianContinuousModification {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) :
    ℝ≥0 → Ω → ℝ := fun t ω => brownianDyadicLimit (fun s => X s ω) t

lemma brownianContinuousModification_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (X t)) (t : ℝ≥0) :
    Measurable (brownianContinuousModification X t) :=
  Measurable.limsup (fun n => hm (brownianDyadicLeft n t))

/-- One full-measure event controls all nonnegative times of the constructed version. -/
lemma brownianContinuousModification_continuous_paths {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (X : ℝ≥0 → Ω → ℝ)
    (hb : ∀ᵐ ω ∂P, ∀ N : ℕ, ∀ᶠ n in atTop, ∀ j, j < N*2^n →
      ‖X (brownianDyadicGrid n (j+1)) ω-X (brownianDyadicGrid n j) ω‖ ≤ (7/8 : ℝ)^n) :
    ∀ᵐ ω ∂P, Continuous (fun t => brownianContinuousModification X t ω) :=
  hb.mono fun ω hω => brownianDyadicLimit_continuous (fun s => X s ω) hω

/-- Identification with the original coordinates uses convergence in probability,
not a pre-existing continuous modification. -/
lemma brownianContinuousModification_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (X : ℝ≥0 → Ω → ℝ)
    (hm : ∀ t, Measurable (X t))
    (hb : ∀ᵐ ω ∂P, ∀ N : ℕ, ∀ᶠ n in atTop, ∀ j, j < N*2^n →
      ‖X (brownianDyadicGrid n (j+1)) ω-X (brownianDyadicGrid n j) ω‖ ≤ (7/8 : ℝ)^n)
    (hp : ∀ t, TendstoInMeasure P (fun n => X (brownianDyadicLeft n t)) atTop (X t))
    (t : ℝ≥0) : brownianContinuousModification X t =ᵐ[P] X t := by
  apply tendstoInMeasure_ae_unique (f := fun n => X (brownianDyadicLeft n t))
    (u := atTop) _ (hp t)
  apply tendstoInMeasure_of_tendsto_ae
    (fun n => (hm (brownianDyadicLeft n t)).aestronglyMeasurable)
  exact hb.mono fun ω hω => brownianDyadicStep_tendsto (fun s => X s ω) t hω

end LaguerreGeneral.Internal
