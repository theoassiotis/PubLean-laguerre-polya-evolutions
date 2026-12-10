module

public import InterlacingDiffusions.Stochastic.FiniteIndependentBrownian

/-! A complete shared finite-driver Brownian basis, constructed from one
supplied actual scalar Brownian motion. The first completion makes its AE
measurable evaluations measurable; the finite product supplies independence;
the final completion supplies a complete ambient probability basis. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ProbabilityTheory

namespace InterlacingDiffusions.Stochastic

/-- Independence of given sub-sigma-algebras survives ambient completion. -/
theorem indep_completion {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (m₁ m₂ : MeasurableSpace Ω) (h : Indep m₁ m₂ P) :
    @Indep (@NullMeasurableSpace Ω mΩ P) m₁ m₂
      (@NullMeasurableSpace.instMeasurableSpace Ω mΩ P) P.completion := by
  apply (@Indep_iff (@NullMeasurableSpace Ω mΩ P) m₁ m₂
    (@NullMeasurableSpace.instMeasurableSpace Ω mΩ P) P.completion).mpr
  intro S A hS hA
  exact (@Indep_iff Ω m₁ m₂ mΩ P).mp h S A hS hA

/-- Concrete complete finite sample space for copies of a supplied scalar
Brownian motion. No Brownian existence theorem is hidden in this definition. -/
abbrev FiniteBrownianCompleteSpace {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (P : Measure Ω) :=
  NullMeasurableSpace (ι → NullMeasurableSpace Ω P) (Measure.pi (fun _ : ι => P.completion))

/-- Actual twice-completed product probability: scalar completion followed by
finite independent product followed by ambient completion. -/
def finiteBrownianCompleteMeasure {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (P : Measure Ω) : Measure (FiniteBrownianCompleteSpace (ι := ι) P) :=
  (Measure.pi (fun _ : ι => P.completion)).completion

/-- Actual finite copied coordinate paths on the complete shared basis. -/
def finiteBrownianCompleteCopy {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (i : ι) (t : ℝ≥0)
    (ω : FiniteBrownianCompleteSpace (ι := ι) P) : ℝ := B t (ω i)

/-- The common finite-vector natural filtration embedded into the complete
ambient product basis. It is not replaced by separate coordinate filtrations. -/
def finiteBrownianCompleteFiltration {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (FiniteBrownianCompleteSpace (ι := ι) P)) :=
  completionFiltration
    (finiteBrownianFiltration (ι := ι) (fun t (ω : NullMeasurableSpace Ω P) => B t ω)
      (scalarBrownian_completion_measurable P B hB))
    (Measure.pi (fun _ : ι => P.completion))

theorem finiteBrownianCompleteMeasure_probability {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (finiteBrownianCompleteMeasure (ι := ι) P) := by
  have : IsProbabilityMeasure P.completion := completion_probability P
  exact completion_probability (Measure.pi (fun _ : ι => P.completion))

theorem finiteBrownianCompleteMeasure_complete {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] (P : Measure Ω) :
    (finiteBrownianCompleteMeasure (ι := ι) P).IsComplete := by
  dsimp [finiteBrownianCompleteMeasure]
  infer_instance

/-- One actual scalar Brownian motion produces every exact Brownian-driver
input used by finite-dimensional canonical Itô: common filtration adaptation,
individual past independence, pair cross independence and pair joint past
independence, on an actual complete probability basis. The sole Brownian
existence premise is the supplied scalar hB. -/
theorem finiteBrownianComplete_contract {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) :
    let Q := finiteBrownianCompleteMeasure (ι := ι) P
    let C := finiteBrownianCompleteCopy (ι := ι) P B
    let ℱ := finiteBrownianCompleteFiltration (ι := ι) P B hB
    (∀ i, IsBrownianReal (C i) Q) ∧
    (∀ i, StronglyAdapted ℱ (C i)) ∧
    (∀ i s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => C i t ω - C i s ω) inferInstance) (ℱ s) Q) ∧
    (∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => C i t ω - C i s ω) (fun ω => C j t ω - C j s ω) Q) ∧
    (∀ i j, i ≠ j → ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => (C i t ω - C i s ω, C j t ω - C j s ω)) inferInstance)
      (ℱ s) Q) := by
  have : IsProbabilityMeasure P.completion := completion_probability P
  let D : ℝ≥0 → NullMeasurableSpace Ω P → ℝ := fun t ω => B t ω
  have hD : IsBrownianReal D P.completion := scalarBrownian_isBrownianReal_completion P B hB
  have hDm : ∀ t, Measurable (D t) := scalarBrownian_completion_measurable P B hB
  let R := Measure.pi (fun _ : ι => P.completion)
  let ℱ₀ := finiteBrownianFiltration (ι := ι) D hDm
  let W := finiteBrownianCopy (ι := ι) D
  have hW (i) : IsBrownianReal (W i) R := finiteBrownianCopy_isBrownianReal P.completion D hD i
  have hWa (i) : StronglyAdapted ℱ₀ (W i) := finiteBrownianCopy_stronglyAdapted D hDm i
  have hWm (i) (t) : Measurable (W i t) := (hDm t).comp (measurable_pi_apply i)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact completion_isBrownianReal R (W i) (hW i) (hWm i)
  · intro i
    exact completionFiltration_stronglyAdapted ℱ₀ R (W i) (hWa i)
  · intro i s t hst
    exact completionFiltration_increment_indep ℱ₀ R (W i)
      (finiteBrownianCopy_increment_indep P.completion D hD hDm i) s t hst
  · intro i j hij s t _
    exact indep_completion R _ _
      (finiteBrownianCopy_cross_increment_indep P.completion D hDm i j hij s t)
  · intro i j _ s t hst
    exact indep_completion R _ _
      (finiteBrownianCopy_joint_increment_indep P.completion D hD hDm i j s t hst)

end InterlacingDiffusions.Stochastic
