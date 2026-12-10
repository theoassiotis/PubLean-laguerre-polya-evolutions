module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorCoalescingRestart

/-! Joint terminal rectangle events at the actual first collision. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic.ScalarWeakLaw

namespace InterlacingDiffusions.Stochastic

/-- Run the retained continuous paths for the actual residual duration and
compare them with the retained ordered thresholds. -/
def pathTerminalThreshold {n : ℕ} (v : Fin n → ℝ) :
    Set (ℝ≥0 × (Fin n → ContinuousMap ℝ≥0 ℝ)) :=
  {q | ∀ i, q.2 i q.1 ≤ v i}

theorem measurableSet_pathTerminalThreshold {n : ℕ} (v : Fin n → ℝ) :
    MeasurableSet (pathTerminalThreshold v) := by
  have hEval (i : Fin n) :
      Measurable (fun q : ℝ≥0 × (Fin n → ContinuousMap ℝ≥0 ℝ) => q.2 i q.1) := by
    exact measurable_uncurry_of_continuous_of_measurable
      (u := fun s (w : Fin n → ContinuousMap ℝ≥0 ℝ) => w i s)
      (fun w => (w i).continuous) (fun s =>
        (ContinuousMap.measurable_eval s).comp (measurable_pi_apply i))
  have he : pathTerminalThreshold v =
      ⋂ i : Fin n, {q : ℝ≥0 × (Fin n → ContinuousMap ℝ≥0 ℝ) | q.2 i q.1 ≤ v i} := by
    ext q
    simp only [pathTerminalThreshold, mem_ofPred_eq, mem_iInter]
  rw [he]
  exact MeasurableSet.iInter fun i => measurableSet_le (hEval i) measurable_const

end InterlacingDiffusions.Stochastic

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

variable {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] {B : Fin (n+1) → ℝ≥0 → Ω → ℝ}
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

/-- On any measurable branch of an actually collided adjacent pair,
the mass of the original coalescing rectangle is the exact lower-dimensional
restart integral, with the original random remaining duration. -/
theorem globalScalarFirstCollision_coalescingThreshold_mass
    (g : ℝ → ℝ) (hg : Continuous g) (x : Fin (n+1) → ℝ) (T : ℝ≥0) (p : Fin n)
    {r : Ω → ℝ≥0} (hr : IsStoppingTime ℱ (fun ω => (r ω : WithTop ℝ≥0)))
    (hClock : r = cappedCollisionTime
      (fun t ω i => transformedGlobalScalarPaths hσ Z g x i t ω) T)
    {A : Set Ω} (hA : MeasurableSet[hr.measurableSpace] A)
    (hPair : A ⊆ firstCollisionAdjacentEvent (transformedGlobalScalarPaths hσ Z g x) T p)
    (v : Fin (n+1) → ℝ) (hv : v p.castSucc ≤ v p.succ) :
    let X := transformedGlobalScalarPaths hσ Z g x
    let R := Measure.map (fun ω => (T-r ω, fun i => (Z i (x i)).path (r ω) ω)) (P.restrict A)
    P (coalescingThresholdEvent (coalescingPaths X T) v ∩ A) =
      (R.bind (fun q => Measure.map (fun w => (w.1, coalescingDeleteReadout g hg p w.2))
        (((Kernel.id : Kernel ℝ≥0 ℝ≥0) ∥ₖ globalScalarJointContinuousPathKernel hσ Z) q)))
          (pathTerminalThreshold (v ∘ p.succ.succAbove)) := by
  let X := transformedGlobalScalarPaths hσ Z g x
  let δ := fun ω => T-r ω
  have hr₀ : Measurable[hr.measurableSpace] r := by
    simpa only [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
      using hr.measurable.untopA
  have hδ : Measurable[hr.measurableSpace] δ := by
    let : MeasurableSpace Ω := hr.measurableSpace
    exact measurable_const.sub hr₀
  let V := coalescingStoppedSurvivorPath X
    (transformedGlobalScalarPaths_continuous hσ Z g hg x) r p
  have hVm : Measurable V :=
    measurable_coalescingStoppedSurvivorPath X
      (transformedGlobalScalarPaths_continuous hσ Z g hg x)
      (fun i t => (((transformedGlobalScalarPaths_adapted hσ Z g hg x i) t).mono
        (ℱ.le t)).measurable) (hr₀.mono hr.measurableSpace_le le_rfl) p
  let E := pathTerminalThreshold (v ∘ p.succ.succAbove)
  have hE : MeasurableSet E := measurableSet_pathTerminalThreshold _
  have h := globalScalarFirstCollision_coalescingSurvivor_law hσ Z hσb hPaths hVector hNull
    g hg x T p hr hClock δ hδ hA hPair
  have hValue := congrArg (fun μ : Measure (ℝ≥0 × (Fin n → ContinuousMap ℝ≥0 ℝ)) => μ E) h
  have hMeas : Measurable (fun ω => (δ ω, V ω)) :=
    (hδ.mono hr.measurableSpace_le le_rfl).prodMk hVm
  change Measure.map (fun ω => (δ ω, V ω)) (P.restrict A) E = _ at hValue
  rw [Measure.map_apply hMeas hE, Measure.restrict_apply (hMeas hE)] at hValue
  have he : coalescingThresholdEvent (coalescingPaths X T) v ∩ A =
      (fun ω => (δ ω, V ω)) ⁻¹' E ∩ A := by
    ext ω
    simp only [mem_inter_iff]
    apply and_congr_left
    intro hω
    have hp := hPair hω
    have hrt : r ω ≤ T := by
      rw [hClock]
      exact cappedCollisionTime_le _ T ω
    have hsum : r ω + δ ω = T := add_tsub_cancel_of_le hrt
    have hd := coalescingPaths_restart_delete_first_collision X T (δ ω) ω p hp
    have hs := coalescingPaths_restart_first_collision_threshold_iff X T (δ ω) ω p hp v hv
    have hClockω : r ω = cappedCollisionTime (fun t ω i => X i t ω) T ω := congrFun hClock ω
    rw [← hClockω, hsum] at hd hs
    change (∀ i, coalescingPaths X T ω i ≤ v i) ↔
      ∀ i, (coalescingPaths X (r ω+δ ω) ω ∘ p.succ.succAbove) i ≤ v (p.succ.succAbove i)
    rw [hsum,hd]
    exact hs
  dsimp only
  rw [he]
  exact hValue

end InterlacingDiffusions.Stochastic.ScalarStartLaw
