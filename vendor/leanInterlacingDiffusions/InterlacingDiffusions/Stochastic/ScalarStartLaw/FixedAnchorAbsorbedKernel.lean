module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorStoppedParameterLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorAbsorbedPath

/-! Genuine conservative compact absorption of the global scale solution
families, with all endpoint mass retained. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic.ScalarWeakLaw

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] {B : ι → ℝ≥0 → Ω → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}
  {σ : ℝ → ℝ} {L C : ℝ≥0}
  (hσ : LipschitzWith L σ)
  (Z : ∀ i x, GlobalScalarSolution P (B i) (hB i) ℱ (hBa i) (hind i) σ hσ.continuous x)

variable (l u : ℝ)

/-- The actual compressed-clock path for each coordinate. -/
def globalScalarAbsorbedPath (i : ι) (x : ℝ) : ℝ≥0 → Ω → ℝ :=
  compactAbsorb (Z i x).path l u

theorem globalScalarAbsorbedPath_stronglyAdapted (i : ι) (x : ℝ) :
    StronglyAdapted ℱ (globalScalarAbsorbedPath hσ Z l u i x) :=
  compactAbsorb_stronglyAdapted ℱ _ (Z i x).adapted (Z i x).continuous_path l u

theorem globalScalarAbsorbedPath_continuous (i : ι) (x : ℝ) (ω : Ω) :
    Continuous (fun t => globalScalarAbsorbedPath hσ Z l u i x t ω) :=
  compactAbsorb_continuous _ l u ω ((Z i x).continuous_path ω)

@[simp] theorem globalScalarAbsorbedPath_initial (i : ι) (x : ℝ) (ω : Ω) :
    globalScalarAbsorbedPath hσ Z l u i x 0 ω = x :=
  (compactAbsorb_initial (Z i x).path l u ω).trans ((Z i x).initial ω)

variable [Fintype ι]

/-- The whole conservative joint path kernel keeps endpoint hits rather than
killing the sample. Both endpoint starts give constant paths. -/
def globalScalarAbsorbedJointKernel :
    Kernel (ι → ℝ) (ι → ContinuousMap ℝ≥0 ℝ) :=
  (globalScalarJointContinuousPathKernel hσ Z).map
    (fun w i => compactAbsorbContinuousPath l u (w i))

omit [Fintype ι] in
private theorem absorbedPathArray_map_measurable :
    Measurable (fun w : ι → ContinuousMap ℝ≥0 ℝ => fun i =>
      compactAbsorbContinuousPath l u (w i)) :=
  Measurable.of_eval fun i => (measurable_compactAbsorbContinuousPath l u).comp (measurable_pi_apply i)

instance globalScalarAbsorbedJointKernel_markov :
    IsMarkovKernel (globalScalarAbsorbedJointKernel hσ Z l u) := by
  unfold globalScalarAbsorbedJointKernel
  exact Kernel.IsMarkovKernel.map _ (absorbedPathArray_map_measurable l u)

/-- The kernel is exactly the law of the original absorbed coordinates. -/
theorem globalScalarAbsorbedJointKernel_apply (x : ι → ℝ) :
    globalScalarAbsorbedJointKernel hσ Z l u x =
      Measure.map (fun ω i => (⟨fun t => globalScalarAbsorbedPath hσ Z l u i (x i) t ω,
        globalScalarAbsorbedPath_continuous hσ Z l u i (x i) ω⟩ : ContinuousMap ℝ≥0 ℝ)) P := by
  rw [globalScalarAbsorbedJointKernel, Kernel.map_apply _ (absorbedPathArray_map_measurable l u),
    globalScalarJointContinuousPathKernel_apply,
    Measure.map_map (absorbedPathArray_map_measurable l u)
      (globalScalarJointContinuousPath_measurable hσ Z x)]
  congr 1

/-- Independent actual free drivers give the exact full product marginal
after compact absorption, including all boundary atoms. -/
theorem globalScalarAbsorbedJointKernel_map_eval
    (hσb : ∀ z, ‖σ z‖ ≤ (C : ℝ))
    (hPaths : iIndepFun (fun i ω t => B i t ω) P)
    (q : ℝ≥0 → ℝ → Measure ℝ)
    (hQ : ∀ i x t, Measure.map (globalScalarAbsorbedPath hσ Z l u i x t) P = q t x)
    (x : ι → ℝ) (t : ℝ≥0) :
    Measure.map (fun w : ι → ContinuousMap ℝ≥0 ℝ => fun i => w i t)
      (globalScalarAbsorbedJointKernel hσ Z l u x) =
      Measure.pi (fun i => q t (x i)) := by
  have hA := absorbedPathArray_map_measurable (ι := ι) l u
  have hEval : Measurable (fun w : ι → ContinuousMap ℝ≥0 ℝ => fun i => w i t) :=
    Measurable.of_eval fun i => (ContinuousMap.measurable_eval t).comp (measurable_pi_apply i)
  rw [globalScalarAbsorbedJointKernel, Kernel.map_apply _ hA,
    globalScalarJointContinuousPathKernel_apply,
    globalScalarJointContinuousPath_product_law hσ hσb Z hPaths, Measure.map_map hEval hA]
  let f (w : ContinuousMap ℝ≥0 ℝ) := compactAbsorbContinuousPath l u w t
  have hf : Measurable f :=
    (ContinuousMap.measurable_eval t).comp (measurable_compactAbsorbContinuousPath l u)
  change Measure.map (fun w i => f (w i))
    (Measure.pi (fun i => Measure.map (Z i (x i)).continuousPath P)) = _
  rw [Measure.pi_map_pi (fun _ => hf.aemeasurable)]
  congr 1
  funext i
  rw [Measure.map_map hf (Z i (x i)).continuousPath_measurable, ← hQ i (x i) t]
  rfl

end InterlacingDiffusions.Stochastic.ScalarStartLaw
