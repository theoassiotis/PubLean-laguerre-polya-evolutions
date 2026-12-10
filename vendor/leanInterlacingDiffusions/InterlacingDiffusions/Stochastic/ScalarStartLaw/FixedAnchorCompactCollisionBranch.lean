module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorCoalescingThreshold
public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorSurvival

/-! The selected first collision before any genuine compact free-path exit. -/

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

/-- The selected collision branch on which every free coordinate is alive
in the compact interval through the actual collision. -/
def compactFirstCollisionPairEvent {Ω : Type*} {n : ℕ}
    (X : Fin (n+1) → ℝ≥0 → Ω → ℝ) (l u : ℝ) (T : ℝ≥0) (p : Fin n) : Set Ω :=
  firstCollisionPairEvent X T p ∩
    ⋂ i : Fin (n+1), {ω |
      cappedCollisionTime (fun t ω i => X i t ω) T ω <
        scalarInteriorExit (X i) l u (T+1) ω}

/-- Only the literal spatial survival condition enters this event. The
auxiliary exit cap lies beyond the collision cap. -/
theorem mem_compactFirstCollisionPairEvent_iff {Ω : Type*} {n : ℕ}
    (X : Fin (n+1) → ℝ≥0 → Ω → ℝ) (l u : ℝ) (T : ℝ≥0) (p : Fin n) (ω : Ω)
    (hc : ∀ i, Continuous (fun t => X i t ω)) :
    ω ∈ compactFirstCollisionPairEvent X l u T p ↔
      ω ∈ firstCollisionPairEvent X T p ∧ ∀ i s,
        s ≤ cappedCollisionTime (fun t ω i => X i t ω) T ω → X i s ω ∈ Ioo l u := by
  let r := cappedCollisionTime (fun t ω i => X i t ω) T ω
  have hrt : r < T+1 := (cappedCollisionTime_le _ T ω).trans_lt
    (lt_add_of_pos_right _ (by norm_num))
  simp only [compactFirstCollisionPairEvent, mem_inter_iff, mem_iInter, mem_ofPred_eq]
  exact and_congr_right (fun _ => forall_congr' (fun i =>
    scalarInteriorExit_survives_iff (X i) l u hrt ω (hc i)))

/-- Compact spatial survival through the actual first collision is stopped
information even when the collision stop equals the deterministic cap. -/
theorem measurableSet_compactFirstCollisionPairEvent_stopped
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (ℱ : Filtration ℝ≥0 mΩ) (X : Fin (n+1) → ℝ≥0 → Ω → ℝ)
    (ha : ∀ i, StronglyAdapted ℱ (X i))
    (hc : ∀ i ω, Continuous (fun t => X i t ω))
    (l u : ℝ) (T : ℝ≥0) (p : Fin n)
    (hr : IsStoppingTime ℱ
      (fun ω => (cappedCollisionTime (fun t ω i => X i t ω) T ω : WithTop ℝ≥0))) :
    MeasurableSet[hr.measurableSpace] (compactFirstCollisionPairEvent X l u T p) := by
  refine (measurableSet_firstCollisionPairEvent_stopped ℱ X ha hc T p hr).inter
    (MeasurableSet.iInter fun i => ?_)
  have hτ := scalarInteriorExit_isStoppingTime ℱ (X i) l u (T+1) (ha i) (hc i)
  simpa only [compl_ofPred, not_le, WithTop.coe_lt_coe] using
    ((hτ.measurableSet_stopping_time_le hr).compl)

end InterlacingDiffusions.Stochastic
