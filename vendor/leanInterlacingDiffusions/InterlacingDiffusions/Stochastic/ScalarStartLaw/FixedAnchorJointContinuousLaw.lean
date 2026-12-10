module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorJointRestart
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelContinuousPath

/-! View the joint restart law on actual continuous paths so that path
functionals can be evaluated at a random remaining duration. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic.ScalarWeakLaw

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {ι : Type*}

/-- All time observations of a finite array of continuous paths. -/
def jointPathObservations (w : ι → ContinuousMap ℝ≥0 ℝ) (p : ι × ℝ≥0) : ℝ :=
  w p.1 p.2

theorem jointPathObservations_measurable :
    Measurable (jointPathObservations (ι := ι)) :=
  Measurable.of_eval fun p => (ContinuousMap.measurable_eval p.2).comp (measurable_pi_apply p.1)

private theorem jointPathObservations_comap :
    MeasurableSpace.comap (jointPathObservations (ι := ι)) inferInstance =
      (inferInstance : MeasurableSpace (ι → ContinuousMap ℝ≥0 ℝ)) := by
  apply le_antisymm jointPathObservations_measurable.comap_le
  let m := MeasurableSpace.comap (jointPathObservations (ι := ι)) inferInstance
  have hObs : Measurable[m] (jointPathObservations (ι := ι)) := Measurable.of_comap_le le_rfl
  have hId : @Measurable (ι → ContinuousMap ℝ≥0 ℝ) (ι → ContinuousMap ℝ≥0 ℝ)
      m MeasurableSpace.pi id := by
    let : MeasurableSpace (ι → ContinuousMap ℝ≥0 ℝ) := m
    exact Measurable.of_eval fun i => ContinuousMap.measurable_iff_eval.mpr fun t =>
      (measurable_pi_apply (i,t)).comp hObs
  simpa only [MeasurableSpace.comap_id] using hId.comap_le

/-- The evaluation sigma algebra on the continuous paths determines their
whole law. A measurability claim on the image in all raw paths is unnecessary. -/
theorem measure_map_jointPathObservations_injective :
    Function.Injective (Measure.map (jointPathObservations (ι := ι))) := by
  intro μ ν h
  apply Measure.ext
  intro S hS
  have hs : MeasurableSet[MeasurableSpace.comap (jointPathObservations (ι := ι)) inferInstance] S := by
    rw [jointPathObservations_comap]
    exact hS
  obtain ⟨V, hV, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
  simpa only [Measure.map_apply jointPathObservations_measurable hV] using
    congrArg (fun q : Measure (ι × ℝ≥0 → ℝ) => q V) h

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ι → ℝ≥0 → Ω → ℝ} {hB : ∀ i, IsBrownianReal (B i) P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}
  {σ : ℝ → ℝ} {L C : ℝ≥0}
  (hσ : LipschitzWith L σ) (hσb : ∀ z, ‖σ z‖ ≤ (C : ℝ))
  (Z : ∀ i x, GlobalScalarSolution P (B i) (hB i) ℱ (hBa i) (hind i) σ hσ.continuous x)

/-- Actual continuous free paths as one random element. -/
def globalScalarJointContinuousPath (x : ι → ℝ) (ω : Ω) (i : ι) :
    ContinuousMap ℝ≥0 ℝ := (Z i (x i)).continuousPath ω

theorem globalScalarJointContinuousPath_measurable (x : ι → ℝ) :
    Measurable (globalScalarJointContinuousPath hσ Z x) :=
  Measurable.of_eval fun i => (Z i (x i)).continuousPath_measurable

variable [Fintype ι]

theorem measurable_globalScalarJointContinuousPath_law :
    Measurable (fun x => Measure.map (globalScalarJointContinuousPath hσ Z x) P) := by
  apply Measure.measurable_of_measurable_coe
  intro S hS
  have hs : MeasurableSet[MeasurableSpace.comap (jointPathObservations (ι := ι)) inferInstance] S := by
    rw [jointPathObservations_comap]
    exact hS
  obtain ⟨V,hV,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
  have he (x : ι → ℝ) :
      Measure.map (globalScalarJointContinuousPath hσ Z x) P
          (jointPathObservations ⁻¹' V) =
        Measure.map (globalScalarJointPath hσ Z x) P V := by
    rw [Measure.map_apply (globalScalarJointContinuousPath_measurable hσ Z x)
      (jointPathObservations_measurable hV),
      Measure.map_apply (globalScalarJointPath_measurable hσ Z x) hV]
    rfl
  simp_rw [he]
  exact (Measure.measurable_coe hV).comp (measurable_globalScalarJointPath_law hσ Z)

include hσb

/-- Actual independent drivers give a genuine product of continuous path
laws for all deterministic starting vectors. -/
theorem globalScalarJointContinuousPath_product_law
    (hI : iIndepFun (fun i ω t => B i t ω) P) (x : ι → ℝ) :
    Measure.map (globalScalarJointContinuousPath hσ Z x) P =
      Measure.pi (fun i => Measure.map (Z i (x i)).continuousPath P) := by
  let e := MeasurableEquiv.curry ι ℝ≥0 ℝ
  apply measure_map_jointPathObservations_injective
  apply e.map_measurableEquiv_injective
  rw [Measure.map_map e.measurable jointPathObservations_measurable,
    Measure.map_map e.measurable jointPathObservations_measurable,
    Measure.map_map (e.measurable.comp jointPathObservations_measurable)
      (globalScalarJointContinuousPath_measurable hσ Z x)]
  let f : (i : ι) → ContinuousMap ℝ≥0 ℝ → (ℝ≥0 → ℝ) := fun _ w t => w t
  change Measure.map (fun ω i t => (Z i (x i)).path t ω) P =
    Measure.map (fun w i => f i (w i)) (Measure.pi (fun i => Measure.map (Z i (x i)).continuousPath P))
  rw [globalScalarJointPath_product_law hσ hσb Z hI x,
    Measure.pi_map_pi (fun i => (Measurable.of_eval fun t => ContinuousMap.measurable_eval t).aemeasurable)]
  congr 1
  funext i
  rw [Measure.map_map (Measurable.of_eval fun t => ContinuousMap.measurable_eval t)
    (Z i (x i)).continuousPath_measurable]
  rfl

/-- The joint conditional path mixture lives on the Borel space of
continuous trajectories, with each observed trajectory literal. -/
theorem randomInitialScalarJointContinuousPath_law_eq_bind
    {η : Ω → ι → ℝ}
    (Y : ∀ i, RandomInitialScalarSolution P (B i) (hB i) ℱ (hBa i) (hind i)
      σ hσ.continuous (fun ω => η ω i))
    (hη2 : ∀ i, MemLp (fun ω => η ω i) 2 P)
    (hI : Indep (MeasurableSpace.comap (fun ω i t => B i t ω) inferInstance) (ℱ 0) P)
    {A : Set Ω} (hA : MeasurableSet[ℱ 0] A) :
    Measure.map (fun ω i => (⟨(fun t => (Y i).path t ω), (Y i).continuous_path ω⟩ :
      ContinuousMap ℝ≥0 ℝ)) (P.restrict A) =
      (Measure.map η (P.restrict A)).bind
        (fun x => Measure.map (globalScalarJointContinuousPath hσ Z x) P) := by
  let Yc (ω : Ω) (i : ι) : ContinuousMap ℝ≥0 ℝ := ⟨(fun t => (Y i).path t ω), (Y i).continuous_path ω⟩
  have hYc : Measurable Yc := Measurable.of_eval fun i =>
    ContinuousMap.measurable_iff_eval.mpr fun t => (((Y i).adapted t).mono (ℱ.le t)).measurable
  apply measure_map_jointPathObservations_injective
  rw [Measure.map_map jointPathObservations_measurable hYc,
    Measure.map_bind (measurable_globalScalarJointContinuousPath_law hσ Z).aemeasurable
      jointPathObservations_measurable.aemeasurable]
  have hMap (x : ι → ℝ) := Measure.map_map (μ := P) jointPathObservations_measurable
    (globalScalarJointContinuousPath_measurable hσ Z x)
  simp_rw [hMap]
  exact randomInitialScalarJointPath_law_eq_bind hσ hσb Z Y hη2 hI hA

end InterlacingDiffusions.Stochastic.ScalarStartLaw
