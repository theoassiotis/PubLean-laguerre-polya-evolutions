module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorJointContinuousLaw
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.ScalarTimeShiftStoppedStart
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.BrownianRestartVector

/-! Conditional joint law of the actual scale paths after stopping. -/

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
  (hσ : LipschitzWith L σ) (hσb : ∀ z, ‖σ z‖ ≤ (C : ℝ))
  (Z : ∀ i x, GlobalScalarSolution P (B i) (hB i) ℱ (hBa i) (hind i) σ hσ.continuous x)
  (hPaths : iIndepFun (fun i ω t => B i t ω) P)
  (hVector : ∀ s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω i => B i t ω - B i s ω) inferInstance) (ℱ s) P)
  (hNull : ∀ N : Set Ω, P N = 0 → MeasurableSet[ℱ 0] N)

include hσb hPaths hVector hNull

/-- The whole actual joint free-path law after a bounded stopping time is
the deterministic-start mixture from the actual stopped vector. The output
is the joint Borel continuous path law on every stopped-measurable event. -/
theorem globalScalarJointContinuousPath_stoppedFuture_law_eq_bind
    (x : ι → ℝ) {r : Ω → ℝ≥0}
    (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hCap : ∀ᵐ ω ∂P, r ω ≤ T)
    {A : Set Ω} (hA : MeasurableSet[hr.measurableSpace] A) :
    Measure.map (fun ω i => (⟨fun t => (Z i (x i)).path (r ω + t) ω,
        ((Z i (x i)).continuous_path ω).comp (continuous_const.add continuous_id)⟩ :
        ContinuousMap ℝ≥0 ℝ)) (P.restrict A) =
      (Measure.map (fun ω i => (Z i (x i)).path (r ω) ω) (P.restrict A)).bind
        (fun y => Measure.map (globalScalarJointContinuousPath hσ Z y) P) := by
  let ℱr := stoppedShiftFiltration ℱ r hr
  let B' (i : ι) := fun t ω => brownianFuture (B i) r ω t
  let hB' (i : ι) := brownianFuture_isBrownianReal_of_stoppingTime (hB i) (hBa i) (hind i) hr
  let hBa' (i : ι) := brownianFuture_stronglyAdapted_stoppedShiftFiltration
    (hBa i) (hB i).cont hNull hr
  let hind' (i : ι) (s t : ℝ≥0) (hst : s ≤ t) :=
    brownianFuture_increment_indep_stoppedShiftFiltration (hB i) (hBa i) (hind i) hr hst
  have hNull' (N : Set Ω) (_ : MeasurableSet N) (hNP : P N = 0) : MeasurableSet[ℱr 0] N :=
    le_stoppedShiftFiltration hr 0 _ (hNull _ hNP)
  let Y (i : ι) := globalScalarSolution_stoppedShiftedRandomInitial hNull (Z i (x i)) hr
  let W (i : ι) (y : ℝ) : GlobalScalarSolution P (B' i) (hB' i) ℱr
      (hBa' i) (hind' i) σ hσ.continuous y :=
    (exists_global_scalar_bounded (hB' i) ℱr (hBa' i) (hind' i) hNull' σ L C hσ hσb y).some
  have hEta (i : ι) : MemLp (fun ω => (Z i (x i)).path (r ω) ω) 2 P :=
    globalScalarSolution_stopped_memLp_of_bounded (Z i (x i)) C hσb hr T hCap
  have hPast : Indep (MeasurableSpace.comap (fun ω i t => B' i t ω) inferInstance) (ℱr 0) P := by
    rw [show ℱr 0 = hr.measurableSpace from stoppedShiftFiltration_zero hr]
    have h := brownianVectorFuture_indep_of_stoppingTime hB hBa hPaths hVector hr
    apply indep_of_indep_of_le_left h
    exact MeasurableSpace.comap_le_comap_of_eq_comp
      (fun g : ℝ≥0 → ι → ℝ => fun i t => g t i) (by fun_prop) rfl
  have hPaths' : iIndepFun (fun i ω t => B' i t ω) P :=
    brownianVectorFuture_iIndepFun_paths hB hBa hPaths hVector hr
  have hA' : MeasurableSet[ℱr 0] A := (stoppedShiftFiltration_zero hr).symm ▸ hA
  have hL := randomInitialScalarJointContinuousPath_law_eq_bind hσ hσb W Y hEta hPast hA'
  have hLaw (y : ι → ℝ) :
      Measure.map (globalScalarJointContinuousPath hσ W y) P =
      Measure.map (globalScalarJointContinuousPath hσ Z y) P := by
    rw [globalScalarJointContinuousPath_product_law hσ hσb W hPaths',
      globalScalarJointContinuousPath_product_law hσ hσb Z hPaths]
    exact congrArg Measure.pi (funext fun i =>
      (global_scalar_continuousPath_identDistrib (hσ := hσ) hσb (W i (y i)) (Z i (y i))).map_eq)
  simpa only [Y, globalScalarSolution_stoppedShiftedRandomInitial, stoppedShiftIntegrand, hLaw] using hL

end InterlacingDiffusions.Stochastic.ScalarStartLaw
