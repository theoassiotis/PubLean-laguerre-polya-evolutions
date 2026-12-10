module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorCoalescingCompactSurvival
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorCompactFreePaths

/-! Actual compact-killed coalescing rectangle probability on a collision
branch. The stopped-past factor retains both survival and residual time. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory
open LaguerreGeneral.Internal InterlacingDiffusions.Stochastic.ScalarWeakLaw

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

/-- At the actual first collision, the compact-killed coalescing rectangle
reduces to the law of the surviving free coordinate paths restarted at their
actual stopped states. The spatial exit remains part of the event in both
dimensions. Choose the inverse scale extension from
`exists_fixedAnchor_compactFreeScalePaths` for physical (R) trajectories. -/
theorem globalScalarFirstCollision_compactCoalescingThreshold_mass
    (g : ℝ → ℝ) (hg : Continuous g) (x : Fin (n+1) → ℝ)
    (l u : ℝ) (T : ℝ≥0) (p : Fin n)
    (v : Fin (n+1) → ℝ) (hv : v p.castSucc ≤ v p.succ) :
    let X := transformedGlobalScalarPaths hσ Z g x
    let r := cappedCollisionTime (fun t ω i => X i t ω) T
    let A := compactFirstCollisionPairEvent X l u T p
    let R := Measure.map (fun ω => (T-r ω, fun i => (Z i (x i)).path (r ω) ω)) (P.restrict A)
    P ({ω | (∀ i s, s ≤ T → coalescingPaths X s ω i ∈ Ioo l u) ∧
        ω ∈ coalescingThresholdEvent (coalescingPaths X T) v} ∩ firstCollisionPairEvent X T p) =
      (R.bind (fun q => Measure.map (fun w => (w.1, coalescingDeleteReadout g hg p w.2))
        (((Kernel.id : Kernel ℝ≥0 ℝ≥0) ∥ₖ globalScalarJointContinuousPathKernel hσ Z) q)))
          (pathCompactSurvival l u T ∩ pathTerminalThreshold (v ∘ p.succ.succAbove)) := by
  let X := transformedGlobalScalarPaths hσ Z g x
  let r := cappedCollisionTime (fun t ω i => X i t ω) T
  let A := compactFirstCollisionPairEvent X l u T p
  let δ := fun ω => T-r ω
  let E := pathCompactSurvival l u T ∩ pathTerminalThreshold (v ∘ p.succ.succAbove)
  have hc := transformedGlobalScalarPaths_continuous hσ Z g hg x
  have ha := transformedGlobalScalarPaths_adapted hσ Z g hg x
  have hr := transformedGlobalScalarPaths_firstCollision_isStoppingTime hσ Z g hg x T
  have hA := measurableSet_compactFirstCollisionPairEvent_stopped ℱ X ha hc l u T p hr
  have hr₀ : Measurable[hr.measurableSpace] r := by
    simpa only [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
      using hr.measurable.untopA
  have hδ : Measurable[hr.measurableSpace] δ := by
    let : MeasurableSpace Ω := hr.measurableSpace
    exact measurable_const.sub hr₀
  have hE : MeasurableSet E :=
    (measurableSet_pathCompactSurvival l u T).inter (measurableSet_pathTerminalThreshold _)
  have h := globalScalarFirstCollision_coalescingSurvivor_event_mass hσ Z hσb hPaths hVector hNull
    g hg x T p hr rfl δ hδ hA (fun _ hω => hω.1.1) E hE
  have hEq : {ω | (∀ i s, s ≤ T → coalescingPaths X s ω i ∈ Ioo l u) ∧
        ω ∈ coalescingThresholdEvent (coalescingPaths X T) v} ∩ firstCollisionPairEvent X T p =
      {ω | (δ ω, coalescingStoppedSurvivorPath X hc r p ω) ∈ E} ∩ A := by
    ext ω
    have hrT : r ω ≤ T := cappedCollisionTime_le _ T ω
    have hsum : r ω + δ ω = T := add_tsub_cancel_of_le hrT
    have hThr (hPair : ω ∈ firstCollisionAdjacentEvent X T p) :
        ω ∈ coalescingThresholdEvent (coalescingPaths X T) v ↔
          (δ ω, coalescingStoppedSurvivorPath X hc r p ω) ∈
            pathTerminalThreshold (v ∘ p.succ.succAbove) := by
      have hd := coalescingPaths_restart_delete_first_collision X T (δ ω) ω p hPair
      have hs := coalescingPaths_restart_first_collision_threshold_iff X T (δ ω) ω p hPair v hv
      change coalescingPaths X (r ω+δ ω) ω ∘ p.succ.succAbove = _ at hd
      change (∀ i, coalescingPaths X (r ω+δ ω) ω i ≤ v i) ↔ _ at hs
      rw [hsum] at hd hs
      change (∀ i, coalescingPaths X T ω i ≤ v i) ↔
        ∀ i, (coalescingPaths X (r ω+δ ω) ω ∘ p.succ.succAbove) i ≤ v (p.succ.succAbove i)
      rw [hsum,hd]
      exact hs
    constructor
    · rintro ⟨⟨hS,hV⟩,hP⟩
      have hPast : ω ∈ A := by
        apply (mem_compactFirstCollisionPairEvent_iff X l u T p ω (fun i => hc i ω)).2
        refine ⟨hP,fun i s hs => ?_⟩
        have he := coalescingPaths_eq_free_through_cappedCollisionTime X T s ω hs
        rw [← congrFun he i]
        exact hS i s (hs.trans hrT)
      exact ⟨(coalescingCompactSurvival_iff_survivors X hc l u T p ω hPast).1 hS,
        (hThr hP.1).1 hV⟩ |> fun hEω => ⟨hEω,hPast⟩
    · rintro ⟨⟨hS,hV⟩,hP⟩
      exact ⟨⟨(coalescingCompactSurvival_iff_survivors X hc l u T p ω hP).2 hS,
        (hThr hP.1.1).2 hV⟩,hP.1⟩
  dsimp only
  rw [hEq]
  exact h

end InterlacingDiffusions.Stochastic.ScalarStartLaw
