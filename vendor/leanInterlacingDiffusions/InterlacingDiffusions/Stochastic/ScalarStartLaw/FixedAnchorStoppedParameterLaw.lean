module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorJointStoppedLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorRestartParameter

/-! Joint law of scalar futures and any stopped-past parameter. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic.ScalarWeakLaw

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] {B : ι → ℝ≥0 → Ω → ℝ}
  {hB : ∀ i, IsBrownianReal (B i) P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : ∀ i, StronglyAdapted ℱ (B i)}
  {hind : ∀ i s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B i t ω - B i s ω) inferInstance) (ℱ s) P}
  {σ : ℝ → ℝ} {L C : ℝ≥0}
  (hσ : LipschitzWith L σ)
  (Z : ∀ i x, GlobalScalarSolution P (B i) (hB i) ℱ (hBa i) (hind i) σ hσ.continuous x)

/-- Actual deterministic-start joint path laws as one measurable Markov kernel. -/
def globalScalarJointContinuousPathKernel :
    Kernel (ι → ℝ) (ι → ContinuousMap ℝ≥0 ℝ) :=
  ⟨fun x => Measure.map (globalScalarJointContinuousPath hσ Z x) P,
    measurable_globalScalarJointContinuousPath_law hσ Z⟩

theorem globalScalarJointContinuousPathKernel_apply (x : ι → ℝ) :
    globalScalarJointContinuousPathKernel hσ Z x =
      Measure.map (globalScalarJointContinuousPath hσ Z x) P := rfl

instance globalScalarJointContinuousPathKernel_markov :
    IsMarkovKernel (globalScalarJointContinuousPathKernel hσ Z) :=
  ⟨fun x => by
    rw [globalScalarJointContinuousPathKernel_apply]
    infer_instance⟩

/-- The literal continuations of the original coordinate paths from the
sample's actual stopping clock. -/
def globalScalarStoppedFuturePath (x : ι → ℝ) (r : Ω → ℝ≥0)
    (ω : Ω) (i : ι) : ContinuousMap ℝ≥0 ℝ :=
  ⟨fun t => (Z i (x i)).path (r ω + t) ω,
    ((Z i (x i)).continuous_path ω).comp (continuous_const.add continuous_id)⟩

omit [Fintype ι] in
@[simp] theorem globalScalarStoppedFuturePath_apply (x : ι → ℝ) (r : Ω → ℝ≥0)
    (ω : Ω) (i : ι) (t : ℝ≥0) :
    globalScalarStoppedFuturePath hσ Z x r ω i t = (Z i (x i)).path (r ω + t) ω := rfl

omit [Fintype ι] in
theorem globalScalarStoppedFuturePath_measurable
    (x : ι → ℝ) {r : Ω → ℝ≥0}
    (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0))) :
    Measurable (globalScalarStoppedFuturePath hσ Z x r) := by
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  have ha := stoppedShiftIntegrand_adapted_of_progressive (Z i (x i)).path
    ((Z i (x i)).adapted.isStronglyProgressive_of_continuous (Z i (x i)).continuous_path) hr t
  exact (ha.mono ((stoppedShiftFiltration ℱ r hr).le t)).measurable

variable (hσb : ∀ z, ‖σ z‖ ≤ (C : ℝ))
  (hPaths : iIndepFun (fun i ω t => B i t ω) P)
  (hVector : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω i => B i t ω - B i s ω) inferInstance) (ℱ s) P)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)

include hσb hPaths hVector hNull

/-- Retain an arbitrary stopped-sigma-algebra variable, in particular the
residual duration until a deterministic horizon, together with the actual
restarted paths. The kernel carries the variable unchanged. -/
theorem globalScalarStoppedFuturePath_parameter_law
    {H : Type*} [MeasurableSpace H] (x : ι → ℝ) {r : Ω → ℝ≥0}
    (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hCap : ∀ᵐ ω ∂P, r ω ≤ T)
    (v : Ω → H) (hv : Measurable[hr.measurableSpace] v)
    {A : Set Ω} (hA : MeasurableSet[hr.measurableSpace] A) :
    Measure.map (fun ω => (v ω, globalScalarStoppedFuturePath hσ Z x r ω)) (P.restrict A) =
      (Measure.map (fun ω => (v ω, fun i => (Z i (x i)).path (r ω) ω)) (P.restrict A)).bind
        ((Kernel.id : Kernel H H) ∥ₖ globalScalarJointContinuousPathKernel hσ Z) := by
  let W := globalScalarStoppedFuturePath hσ Z x r
  have hW := globalScalarStoppedFuturePath_measurable hσ Z x hr
  have hy : Measurable (fun ω i => (Z i (x i)).path (r ω) ω) := by
    apply Measurable.of_eval
    intro i
    have he : Measurable (fun ω => globalScalarStoppedFuturePath hσ Z x r ω i 0) :=
      (ContinuousMap.measurable_eval 0).comp ((measurable_pi_apply i).comp hW)
    simpa only [globalScalarStoppedFuturePath_apply, add_zero] using he
  apply map_parameter_future_eq_bind hr.measurableSpace_le hv hy hW
    (globalScalarJointContinuousPathKernel hσ Z) _ hA
  intro D hD
  exact globalScalarJointContinuousPath_stoppedFuture_law_eq_bind
    hσ hσb Z hPaths hVector hNull x hr T hCap hD

end InterlacingDiffusions.Stochastic.ScalarStartLaw
