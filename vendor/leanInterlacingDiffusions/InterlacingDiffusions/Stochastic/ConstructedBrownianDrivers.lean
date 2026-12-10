module

public import InterlacingDiffusions.Stochastic.ConstructedBrownian
public import InterlacingDiffusions.Stochastic.FiniteIndependentBrownianComplete

/-! Unconditional finite independent real Brownian drivers on a concrete
complete, null-augmented shared probability basis. Scalar Brownian existence is
supplied by the actual countable Gaussian/Schauder construction, not assumed. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic

attribute [local instance] gaussianSequenceMeasure_probability

abbrev ConstructedBrownianDriverSpace (ι : Type*) [Fintype ι] :=
  FiniteBrownianCompleteSpace (ι := ι) gaussianSequenceMeasure

def constructedBrownianDriverMeasure (ι : Type*) [Fintype ι] : Measure (ConstructedBrownianDriverSpace ι) :=
  finiteBrownianCompleteMeasure (ι := ι) gaussianSequenceMeasure

def constructedBrownianDriver (ι : Type*) [Fintype ι] : ι → ℝ≥0 → ConstructedBrownianDriverSpace ι → ℝ :=
  finiteBrownianCompleteCopy (ι := ι) gaussianSequenceMeasure constructedBrownian

theorem constructedBrownianDriverMeasure_probability (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (constructedBrownianDriverMeasure ι) :=
  finiteBrownianCompleteMeasure_probability gaussianSequenceMeasure

theorem constructedBrownianDriverMeasure_complete (ι : Type*) [Fintype ι] :
    (constructedBrownianDriverMeasure ι).IsComplete :=
  finiteBrownianCompleteMeasure_complete gaussianSequenceMeasure

/-- The literal common natural filtration, embedded into the completed product
basis, with every ambient null event then added to the initial sigma-algebra. -/
def constructedBrownianDriverFiltration (ι : Type*) [Fintype ι] :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (ConstructedBrownianDriverSpace ι)) := by
  letI := constructedBrownianDriverMeasure_complete ι
  exact nullAugmentedFiltration
    (finiteBrownianCompleteFiltration (ι := ι) gaussianSequenceMeasure constructedBrownian
      constructedBrownian_isBrownianReal) (constructedBrownianDriverMeasure ι)

/-- Actual finite Brownian inputs for vector canonical Itô and scalar reflected
constructors: all Brownian laws, common-filtration adaptation, individual past
independence, pair cross independence, pair-joint past independence, and ambient
null events measurable at time zero. No existence premise remains. -/
theorem constructedBrownianDrivers_contract (ι : Type*) [Fintype ι] :
    let Q := constructedBrownianDriverMeasure ι
    let C := constructedBrownianDriver ι
    let ℱ := constructedBrownianDriverFiltration ι
    (∀ i, IsBrownianReal (C i) Q) ∧
    (∀ i, StronglyAdapted ℱ (C i)) ∧
    (∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => C i t ω - C i s ω) inferInstance) (ℱ s) Q) ∧
    (∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => C i t ω - C i s ω) (fun ω => C j t ω - C j s ω) Q) ∧
    (∀ i j, i ≠ j → ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => (C i t ω - C i s ω, C j t ω - C j s ω)) inferInstance)
      (ℱ s) Q) ∧
    (∀ N : Set (ConstructedBrownianDriverSpace ι), Q N = 0 → MeasurableSet[ℱ 0] N) := by
  let Q := constructedBrownianDriverMeasure ι
  let C := constructedBrownianDriver ι
  let ℱ₀ := finiteBrownianCompleteFiltration (ι := ι) gaussianSequenceMeasure constructedBrownian
    constructedBrownian_isBrownianReal
  have : Q.IsComplete := constructedBrownianDriverMeasure_complete ι
  obtain ⟨hC, hCa, hind, hcross, hjoint⟩ :=
    finiteBrownianComplete_contract (ι := ι) gaussianSequenceMeasure constructedBrownian
      constructedBrownian_isBrownianReal
  refine ⟨hC, ?_, ?_, hcross, ?_, ?_⟩
  · intro i
    exact stronglyAdapted_nullAugmentedFiltration ℱ₀ Q (C i) (hCa i)
  · intro i s t hst
    exact indep_nullAugmentation_of_absolutelyContinuous (P := Q) (Q := Q)
      Measure.AbsolutelyContinuous.rfl _ _ (hind i s t hst)
  · intro i j hij s t hst
    exact indep_nullAugmentation_of_absolutelyContinuous (P := Q) (Q := Q)
      Measure.AbsolutelyContinuous.rfl _ _ (hjoint i j hij s t hst)
  · intro N hN
    exact nullAugmentedFiltration_null_initial ℱ₀ Q N hN

/-- A common AE event gives continuity of the actual finite vector of drivers. -/
theorem constructedBrownianDrivers_vector_continuous (ι : Type*) [Fintype ι] :
    ∀ᵐ ω ∂constructedBrownianDriverMeasure ι,
      Continuous (fun t => fun i => constructedBrownianDriver ι i t ω) := by
  have hC := (constructedBrownianDrivers_contract ι).1
  filter_upwards [ae_all_iff.mpr (fun i => (hC i).cont)] with ω hω
  exact continuous_pi hω

end InterlacingDiffusions.Stochastic
