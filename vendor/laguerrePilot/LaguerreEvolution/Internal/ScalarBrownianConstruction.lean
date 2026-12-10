module

public import LaguerreEvolution.Internal.GaussianProjectiveExtension
public import LaguerreEvolution.Internal.BrownianContinuousConstruction

/-! An actual scalar Brownian probability space.  The measure is the extension of the
finite Gaussian Brownian laws.  The process is the measurable dyadic-limit modification
of its canonical coordinates.  No Brownian-existence hypothesis is used. -/
@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace LaguerreGeneral.Internal.ScalarBrownianConstruction

/-- The constructed Gaussian probability measure on the raw real path space. -/
noncomputable def measure : Measure (ℝ≥0 → ℝ) :=
  GaussianProjectiveExtension.brownianProjectiveLimit

instance isProbabilityMeasure_measure : IsProbabilityMeasure measure :=
  GaussianProjectiveExtension.isProbabilityMeasure_brownianProjectiveLimit

/-- The canonical coordinates have exactly the Brownian finite-dimensional laws. -/
theorem isPreBrownianReal_coordinates : IsPreBrownianReal (fun (t : ℝ≥0) (ω : ℝ≥0 → ℝ) => ω t) measure :=
  isPreBrownianReal_eval GaussianProjectiveExtension.isProjectiveLimit_brownianProjectiveLimit

/-- The scalar process is an explicit measurable dyadic-limit modification of the coordinates. -/
noncomputable def process : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ :=
  brownianContinuousModification (fun (t : ℝ≥0) (ω : ℝ≥0 → ℝ) => ω t)

theorem measurable_process (t : ℝ≥0) : Measurable (process t) := by
  change Measurable (brownianContinuousModification (fun (s : ℝ≥0) (ω : ℝ≥0 → ℝ) => ω s) t)
  exact brownianContinuousModification_measurable _ measurable_eval t

private theorem ae_dyadic_bound :
    ∀ᵐ ω ∂measure, ∀ N : ℕ, ∀ᶠ n in atTop, ∀ j, j < N*2^n →
      ‖ω (brownianDyadicGrid n (j+1))-ω (brownianDyadicGrid n j)‖ ≤ (7/8 : ℝ)^n :=
  (ae_dyadic_increments_eventually_small isPreBrownianReal_coordinates).mono
    fun _ω hω N => (hω N).mono fun _n hn j hj => (hn j hj).le

/-- Each constructed coordinate agrees almost surely with the original canonical coordinate. -/
theorem process_ae_eq_eval (t : ℝ≥0) : process t =ᵐ[measure] fun ω => ω t := by
  change brownianContinuousModification (fun (s : ℝ≥0) (ω : ℝ≥0 → ℝ) => ω s) t =ᵐ[measure] _
  exact brownianContinuousModification_ae_eq (fun (t : ℝ≥0) (ω : ℝ≥0 → ℝ) => ω t) measurable_eval ae_dyadic_bound
    (fun s => tendstoInMeasure_of_tendsto_time isPreBrownianReal_coordinates _ s
      (brownianDyadicLeft_tendsto s)) t

/-- One event of probability one carries continuous sample paths at every nonnegative time. -/
theorem continuous_paths : ∀ᵐ ω ∂measure, Continuous (fun t => process t ω) := by
  change ∀ᵐ ω ∂measure, Continuous (fun t => brownianContinuousModification
    (fun (s : ℝ≥0) (ω : ℝ≥0 → ℝ) => ω s) t ω)
  exact brownianContinuousModification_continuous_paths (fun (t : ℝ≥0) (ω : ℝ≥0 → ℝ) => ω t) ae_dyadic_bound

/-- The constructed scalar process is genuinely Brownian for the constructed probability measure. -/
theorem isBrownianReal_process : IsBrownianReal process measure where
  toIsPreBrownianReal :=
    isPreBrownianReal_coordinates.congr (fun t => (process_ae_eq_eval t).symm)
  cont := continuous_paths

/-- Unconditional scalar Brownian existence, with globally measurable coordinates. -/
theorem exists_measurable_brownian :
    ∃ P : Measure (ℝ≥0 → ℝ), IsProbabilityMeasure P ∧
      ∃ B : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ, IsBrownianReal B P ∧ ∀ t, Measurable (B t) :=
  ⟨measure, inferInstance, process, isBrownianReal_process, measurable_process⟩

end LaguerreGeneral.Internal.ScalarBrownianConstruction
