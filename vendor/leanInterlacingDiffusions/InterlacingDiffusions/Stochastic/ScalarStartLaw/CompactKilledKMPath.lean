module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.CompactKilledKMProduct
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKillingMap
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.RestartKernelContinuousPath

/-! The measurable observation, survival gate and alternating product action
used at the first free collision. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators
open InterlacingDiffusions.Stochastic.ScalarWeakLaw

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- The literal capped exit of a continuous scalar path. -/
def compactContinuousPathExit (l u : ℝ) (V : ℝ≥0) (w : ContinuousMap ℝ≥0 ℝ) : ℝ≥0 :=
  pathExit l u V (fun t => w t)

theorem measurable_compactContinuousPathExit (l u : ℝ) (V : ℝ≥0) :
    Measurable (compactContinuousPathExit l u V) :=
  (pathExit_measurable l u V).comp (Measurable.of_eval fun v => ContinuousMap.measurable_eval v)

theorem compactContinuousPathExit_eq {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    (hX : ∀ ω, Continuous (fun t => X t ω)) (l u : ℝ) (V : ℝ≥0) (ω : Ω) :
    compactContinuousPathExit l u V ⟨fun t => X t ω,hX ω⟩ = scalarInteriorExit X l u V ω := by
  exact pathExit_eq l u V _ (hX ω)

/-- The event in the product of elapsed time and future paths that all
coordinates remain in the actual compact strip through observation. -/
def compactJointSurvival {n : ℕ} (l u : ℝ) (V : ℝ≥0) :
    Set (ℝ≥0 × (Fin n → ContinuousMap ℝ≥0 ℝ)) :=
  {q | ∀ i, q.1 < compactContinuousPathExit l u V (q.2 i)}

theorem measurableSet_compactJointSurvival {n : ℕ} (l u : ℝ) (V : ℝ≥0) :
    MeasurableSet (compactJointSurvival (n := n) l u V) := by
  rw [show compactJointSurvival (n := n) l u V = ⋂ i : Fin n,
      {q : ℝ≥0 × (Fin n → ContinuousMap ℝ≥0 ℝ) |
        q.1 < compactContinuousPathExit l u V (q.2 i)} by
    ext q
    simp [compactJointSurvival]]
  refine MeasurableSet.iInter (fun i => ?_)
  exact measurableSet_lt measurable_fst
    ((measurable_compactContinuousPathExit l u V).comp ((measurable_pi_apply i).comp measurable_snd))

/-- A signed test observed on the surviving free coordinates. -/
def compactJointSurvivalTest {n : ℕ} (l u : ℝ) (V : ℝ≥0) (g : ℝ → ℝ)
    (f : (Fin n → ℝ) → ℝ) : ℝ≥0 × (Fin n → ContinuousMap ℝ≥0 ℝ) → ℝ :=
  (compactJointSurvival l u V).indicator (fun q => f (fun i => g (q.2 i q.1)))

theorem measurable_compactJointSurvivalTest {n : ℕ} (l u : ℝ) (V : ℝ≥0)
    (g : ℝ → ℝ) (hg : Measurable g) (f : (Fin n → ℝ) → ℝ) (hf : Measurable f) :
    Measurable (compactJointSurvivalTest l u V g f) := by
  apply Measurable.indicator _ (measurableSet_compactJointSurvival l u V)
  apply hf.comp
  apply Measurable.of_eval
  intro i
  let obs : (ℝ≥0 × (Fin n → ContinuousMap ℝ≥0 ℝ)) → ℝ≥0 × RealPath :=
    fun q => (q.1,fun t => q.2 i t)
  have hObs : Measurable obs :=
    measurable_fst.prodMk (Measurable.of_eval
      (fun t => (ContinuousMap.measurable_eval t).comp ((measurable_pi_apply i).comp measurable_snd)))
  have he : (fun q : ℝ≥0 × (Fin n → ContinuousMap ℝ≥0 ℝ) => q.2 i q.1) =
      measurablePathEvaluation ∘ obs :=
    funext fun q => (measurablePathEvaluation_eq _ (q.2 i).continuous q.1).symm
  change Measurable (g ∘ fun q : ℝ≥0 × (Fin n → ContinuousMap ℝ≥0 ℝ) => q.2 i q.1)
  rw [he]
  exact hg.comp (measurable_measurablePathEvaluation.comp hObs)

theorem norm_compactJointSurvivalTest_le {n : ℕ} (l u : ℝ) (V : ℝ≥0)
    (g : ℝ → ℝ) (f : (Fin n → ℝ) → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ z, ‖f z‖ ≤ C)
    (q : ℝ≥0 × (Fin n → ContinuousMap ℝ≥0 ℝ)) :
    ‖compactJointSurvivalTest l u V g f q‖ ≤ C := by
  by_cases h : q ∈ compactJointSurvival l u V
  · simpa only [compactJointSurvivalTest, indicator_of_mem h] using hf (fun i => g (q.2 i q.1))
  · simp only [compactJointSurvivalTest, indicator_of_notMem h, norm_zero]
    exact hC

/-- The scalar image of a continuous path law, killed at the actual
capped exit, for a given elapsed time. -/
def compactObservationLaw (μ : Measure (ContinuousMap ℝ≥0 ℝ))
    (l u : ℝ) (V : ℝ≥0) (g : ℝ → ℝ) (t : ℝ≥0) : Measure ℝ :=
  Measure.map (fun w => g (w t)) (μ.restrict {w | t < compactContinuousPathExit l u V w})

instance isFiniteMeasure_compactObservationLaw (μ : Measure (ContinuousMap ℝ≥0 ℝ))
    [IsFiniteMeasure μ] (l u : ℝ) (V : ℝ≥0) (g : ℝ → ℝ) (t : ℝ≥0) :
    IsFiniteMeasure (compactObservationLaw μ l u V g t) := by
  unfold compactObservationLaw
  infer_instance

/-- The product of the scalar killed marginals is exactly the joint
observation of the surviving independent paths. -/
theorem integral_compactJointSurvivalTest_eq_pi {n : ℕ}
    (μ : Fin n → Measure (ContinuousMap ℝ≥0 ℝ)) [∀ i, IsFiniteMeasure (μ i)]
    (l u : ℝ) (V : ℝ≥0) (g : ℝ → ℝ) (hg : Measurable g)
    (t : ℝ≥0) (f : (Fin n → ℝ) → ℝ) (hf : Measurable f) :
    (∫ w, compactJointSurvivalTest l u V g f (t,w) ∂Measure.pi μ) =
      ∫ y, f y ∂Measure.pi (fun i => compactObservationLaw (μ i) l u V g t) := by
  let D : Set (Fin n → ContinuousMap ℝ≥0 ℝ) :=
    {w | ∀ i, t < compactContinuousPathExit l u V (w i)}
  have hD : MeasurableSet D := measurable_prodMk_left (measurableSet_compactJointSurvival l u V)
  let obs : (Fin n → ContinuousMap ℝ≥0 ℝ) → (Fin n → ℝ) := fun w i => g (w i t)
  have ho : ∀ _ : Fin n, Measurable (fun (w : ContinuousMap ℝ≥0 ℝ) => g (w t)) :=
    fun _ => hg.comp (ContinuousMap.measurable_eval t)
  have hObs : Measurable obs := Measurable.of_eval (fun i => (ho i).comp (measurable_pi_apply i))
  have hLaw : Measure.map obs ((Measure.pi μ).restrict D) =
      Measure.pi (fun i => compactObservationLaw (μ i) l u V g t) :=
    map_restrict_coordinatewise_eq_pi id measurable_id μ Measure.map_id
      (fun _ => {w | t < compactContinuousPathExit l u V w})
      (fun _ => measurableSet_lt (α := ℝ≥0) measurable_const (measurable_compactContinuousPathExit l u V))
      (fun _ w => g (w t)) ho
  change (∫ w, D.indicator (f ∘ obs) w ∂Measure.pi μ) = _
  rw [integral_indicator hD]
  change (∫ w, f (obs w) ∂(Measure.pi μ).restrict D) = _
  rw [← integral_map hObs.aemeasurable hf.aestronglyMeasurable, hLaw]

/-- At a diagonal starting vector, the stopped-future product action of the
actual compact gate and an alternating terminal test vanishes. -/
theorem integral_compactJointSurvival_alternating_eq_zero {n : ℕ}
    (μ : ℝ → Measure (ContinuousMap ℝ≥0 ℝ)) [∀ x, IsFiniteMeasure (μ x)]
    (l u : ℝ) (V : ℝ≥0) (g : ℝ → ℝ) (hg : Measurable g) (t : ℝ≥0)
    (f : (Fin n → ℝ) → ℝ) (hf : Measurable f) (z : Fin n → ℝ)
    (hz : ¬ Function.Injective z) :
    (∫ w, compactJointSurvivalTest l u V g (chamberAlternatingExtension f) (t,w)
      ∂Measure.pi (fun i => μ (z i))) = 0 := by
  obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hz
  rw [integral_compactJointSurvivalTest_eq_pi _ l u V g hg t _ (measurable_chamberAlternatingExtension hf)]
  exact independentTransitionAction_eq_zero_of_swap
    (fun t z => compactObservationLaw (μ z) l u V g t) t
    (chamberAlternatingExtension f) z i j hij
    (fun y => by
      rw [chamberAlternatingExtension_coordinatePerm, Equiv.Perm.sign_swap hne]
      norm_num)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
