module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.FixedAnchorCompactCollisionBranch

/-! Actual compact survival of priority paths before and after deletion. -/

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory
open LaguerreGeneral.Internal

namespace InterlacingDiffusions.Stochastic

/-- Strict compact survival of a continuous path array through the retained
duration. The computational cap is larger than the maximal duration used. -/
def pathCompactSurvival {n : ℕ} (l u : ℝ) (T : ℝ≥0) :
    Set (ℝ≥0 × (Fin n → ContinuousMap ℝ≥0 ℝ)) :=
  {q | ∀ i, q.1 < scalarInteriorExit (fun s w => w i s) l u (T+1) q.2}

theorem measurableSet_pathCompactSurvival {n : ℕ} (l u : ℝ) (T : ℝ≥0) :
    MeasurableSet (pathCompactSurvival (n := n) l u T) := by
  let Ω := Fin n → ContinuousMap ℝ≥0 ℝ
  let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω) :=
    Filtration.const ℝ≥0 inferInstance le_rfl
  have hτ (i : Fin n) : Measurable (scalarInteriorExit (fun s (w : Ω) => w i s) l u (T+1)) := by
    apply stopping_time_nnreal_measurable (ℱ := ℱ)
    apply scalarInteriorExit_isStoppingTime
    · intro t
      exact ((ContinuousMap.measurable_eval (Y := ℝ) t).comp (measurable_pi_apply i)).stronglyMeasurable
    · intro w
      exact (w i).continuous
  have he : pathCompactSurvival (n := n) l u T =
      ⋂ i : Fin n, {q : ℝ≥0 × Ω | q.1 <
        scalarInteriorExit (fun s (w : Ω) => w i s) l u (T+1) q.2} := by
    ext q
    simp only [pathCompactSurvival, mem_ofPred_eq, mem_iInter]
    rfl
  rw [he]
  exact MeasurableSet.iInter fun i => measurableSet_lt measurable_fst ((hτ i).comp measurable_snd)

theorem mem_pathCompactSurvival_iff {n : ℕ} (l u : ℝ) (T : ℝ≥0)
    (q : ℝ≥0 × (Fin n → ContinuousMap ℝ≥0 ℝ)) (hq : q.1 ≤ T) :
    q ∈ pathCompactSurvival l u T ↔ ∀ i s, s ≤ q.1 → q.2 i s ∈ Ioo l u := by
  have ht : q.1 < T+1 := hq.trans_lt (lt_add_of_pos_right _ (by norm_num))
  change (∀ i, q.1 < scalarInteriorExit (fun s w => w i s) l u (T+1) q.2) ↔ _
  exact forall_congr' fun i =>
    scalarInteriorExit_survives_iff (fun s w => w i s) l u ht q.2 (q.2 i).continuous

/-- Spatial survival of the original coalesced sample on a first-collision
branch is exactly spatial survival of its retained coalesced paths through
the actual remaining duration. Prior compact survival is part of the branch. -/
theorem coalescingCompactSurvival_iff_survivors {Ω : Type*} {n : ℕ}
    (X : Fin (n+1) → ℝ≥0 → Ω → ℝ) (hc : ∀ i ω, Continuous (fun t => X i t ω))
    (l u : ℝ) (T : ℝ≥0) (p : Fin n) (ω : Ω)
    (hω : ω ∈ compactFirstCollisionPairEvent X l u T p) :
    let r := cappedCollisionTime (fun t ω i => X i t ω) T
    (∀ i s, s ≤ T → coalescingPaths X s ω i ∈ Ioo l u) ↔
      (T-r ω, coalescingStoppedSurvivorPath X hc r p ω) ∈ pathCompactSurvival l u T := by
  let r := cappedCollisionTime (fun t ω i => X i t ω) T
  have hrT : r ω ≤ T := cappedCollisionTime_le _ T ω
  have hA := (mem_compactFirstCollisionPairEvent_iff X l u T p ω (fun i => hc i ω)).1 hω
  have hp := hA.1.1
  change _ ↔ (T-r ω, coalescingStoppedSurvivorPath X hc r p ω) ∈ pathCompactSurvival l u T
  rw [mem_pathCompactSurvival_iff l u T _ tsub_le_self]
  constructor
  · intro h i s hs
    exact h (p.succ.succAbove i) (r ω+s)
      (by
        have he : r ω + (T-r ω) = T := add_tsub_cancel_of_le hrT
        rw [← he]
        exact add_le_add_right hs _)
  · intro h i s hs
    by_cases hsr : s ≤ r ω
    · rw [coalescingPaths_eq_free_through_cappedCollisionTime X T s ω hsr]
      exact hA.2 i s hsr
    · have hrs : r ω ≤ s := le_of_not_ge hsr
      have hd : s-r ω ≤ T-r ω := tsub_le_tsub_right hs _
      have hsum : r ω + (s-r ω) = s := add_tsub_cancel_of_le hrs
      have hKeep (j : Fin (n+1)) (hj : j ≠ p.succ) : coalescingPaths X s ω j ∈ Ioo l u := by
        obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hj
        have hh := h k (s-r ω) hd
        change coalescingPaths X (r ω+(s-r ω)) ω (p.succ.succAbove k) ∈ Ioo l u at hh
        rwa [hsum,hk] at hh
      by_cases hi : i = p.succ
      · subst i
        have hCommon : coalescingPaths X s ω p.castSucc = coalescingPaths X s ω p.succ := by
          rw [← hsum, coalescingPaths_restart_at_first_collision]
          apply coalescingPaths_initial_pair_common
          simpa only [firstCollisionAdjacentEvent, mem_ofPred_eq, add_zero] using hp
        rw [← hCommon]
        exact hKeep p.castSucc Fin.castSucc_lt_succ.ne
      · exact hKeep i hi

end InterlacingDiffusions.Stochastic
