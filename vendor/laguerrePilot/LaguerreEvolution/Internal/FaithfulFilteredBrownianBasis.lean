module

public import LaguerreEvolution.Internal.ScalarBrownianConstruction
public import LaguerreEvolution.Internal.FiniteProductBrownianBasis
public import LaguerreEvolution.Internal.LaguerreSourceTransitionFamily
import Mathlib.Tactic

/-! Unconditional existence of the exact filtered Brownian bases used by the
source SDE and transition-kernel theorems. The probability measure, Brownian
drivers and natural filtration are all constructed. -/
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace LaguerreGeneral.Internal

/-- The finite product of the constructed scalar Brownian sample spaces. -/
abbrev FaithfulBrownianSpace (n : ℕ) := Fin n → (ℝ≥0 → ℝ)

/-- A concrete probability measure, with no supplied Brownian process. -/
noncomputable def faithfulBrownianMeasure (n : ℕ) : Measure (FaithfulBrownianSpace n) :=
  Measure.pi fun _ => ScalarBrownianConstruction.measure

instance faithfulBrownianMeasure_isProbability (n : ℕ) :
    IsProbabilityMeasure (faithfulBrownianMeasure n) := by
  unfold faithfulBrownianMeasure
  infer_instance

/-- All seven fields of the unchanged source Brownian-basis structure, in every
finite dimension, on an explicitly constructed probability space. -/
noncomputable def faithfulFilteredBrownianBasis (n : ℕ) :
    SourceBrownianBasis n (FaithfulBrownianSpace n) (faithfulBrownianMeasure n) :=
  FiniteProductBrownianBasis.basis n ScalarBrownianConstruction.isBrownianReal_process
    ScalarBrownianConstruction.measurable_process

/-- Existence has no probability-space, Brownian-process, independence or
continuity hypothesis. Its sole argument is the dimension. -/
theorem exists_faithful_filtered_brownian_basis (n : ℕ) :
    ∃ P : Measure (FaithfulBrownianSpace n), IsProbabilityMeasure P ∧
      Nonempty (SourceBrownianBasis n (FaithfulBrownianSpace n) P) :=
  ⟨faithfulBrownianMeasure n,inferInstance,⟨faithfulFilteredBrownianBasis n⟩⟩

end LaguerreGeneral.Internal
