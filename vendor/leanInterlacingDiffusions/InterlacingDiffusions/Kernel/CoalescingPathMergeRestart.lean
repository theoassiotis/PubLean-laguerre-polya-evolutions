module

public import InterlacingDiffusions.Kernel.CoalescingPathMergeBoundary
import Mathlib.Tactic

/-! Deterministic restart of the actual priority functional at the first free
collision. This is path algebra only: no independence, transition law or strong
Markov property of the free paths is asserted. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
namespace InterlacingDiffusions

/-- Exact time-shift restart when no adjacent free pair has met earlier. Both
finite horizons only have to contain the respective times being evaluated. -/
lemma priorityCoalescingPath_shift_of_no_earlier_meeting {Ω : Type*}
    (X : ℕ → ℝ≥0 → Ω → ℝ) (k : ℕ) (ω : Ω) (s : ℝ≥0)
    (hno : ∀ j, j < k → ∀ u, u < s → X j u ω ≠ X (j+1) u ω) :
    ∀ t T S, s+t ≤ T → t ≤ S →
      priorityCoalescingPath X T k (s+t) ω =
        priorityCoalescingPath (fun j u ω => X j (s+u) ω) S k t ω := by
  classical
  induction k with
  | zero => exact fun _ _ _ _ _ => rfl
  | succ k ih =>
    intro t T S hT hS
    have hnk : ∀ j, j < k → ∀ u, u < s → X j u ω ≠ X (j+1) u ω := by
      intro j hj u hu
      exact hno j (by omega) u hu
    have hp (u : ℝ≥0) (hu : u ≤ t) :
        priorityCoalescingPath X T k (s+u) ω =
          priorityCoalescingPath (fun j v ω => X j (s+v) ω) S k u ω :=
      ih hnk u T S ((show s+u ≤ s+t from by simpa only [add_comm] using add_le_add_left hu s).trans hT) (hu.trans hS)
    have he : ω ∈ pathMeetingEvent (priorityCoalescingPath X T k) (X (k+1)) (s+t) ↔
        ω ∈ pathMeetingEvent
          (priorityCoalescingPath (fun j u ω => X j (s+u) ω) S k)
          (fun u ω => X (k+1) (s+u) ω) t := by
      constructor
      · rintro ⟨u,hu,he⟩
        have hsu : s ≤ u := by
          by_contra! hlt
          have hf := priorityCoalescingPath_eq_free_of_no_earlier_meeting X T k ω u
            (fun j hj v hv => hnk j hj v (hv.trans hlt))
          exact hno k (by omega) u hlt (hf.symm.trans he)
        have hv : u-s ≤ t := (tsub_le_iff_right).mpr (by simpa only [add_comm] using hu)
        have hsum : s+(u-s) = u := add_tsub_cancel_of_le hsu
        refine ⟨u-s,hv,?_⟩
        have hh := hp (u-s) hv
        rw [hsum] at hh
        rw [← hh]
        change priorityCoalescingPath X T k u ω = X (k+1) (s+(u-s)) ω
        rw [hsum]
        exact he
      · rintro ⟨u,hu,he⟩
        refine ⟨s+u,(by simpa only [add_comm] using add_le_add_left hu s),?_⟩
        rw [hp u hu]
        exact he
    change mergeSecondPath (priorityCoalescingPath X T k) (X (k+1)) T (s+t) ω =
      mergeSecondPath (priorityCoalescingPath (fun j u ω => X j (s+u) ω) S k)
        (fun u ω => X (k+1) (s+u) ω) S t ω
    simp only [mergeSecondPath,min_eq_left hT,min_eq_left hS]
    rw [he,hp t le_rfl]

lemma finiteCoalescingPaths_shift_of_no_earlier_meeting {Ω : Type*} {n : ℕ}
    (X : Fin (n+1) → ℝ≥0 → Ω → ℝ) (s t T S : ℝ≥0) (ω : Ω)
    (hno : ∀ i : Fin n, ∀ u, u < s → X i.castSucc u ω ≠ X i.succ u ω)
    (hT : s+t ≤ T) (hS : t ≤ S) :
    finiteCoalescingPaths X T (s+t) ω =
      finiteCoalescingPaths (fun i u ω => X i (s+u) ω) S t ω := by
  have hext : (fun j u ω => finiteFreePathExtension X j (s+u) ω) =
      finiteFreePathExtension (fun i u ω => X i (s+u) ω) := by
    funext j u ω
    unfold finiteFreePathExtension
    split_ifs <;> rfl
  ext i
  have hh := priorityCoalescingPath_shift_of_no_earlier_meeting
    (finiteFreePathExtension X) i.val ω s ?_ t T S hT hS
  · simpa only [finiteCoalescingPaths,hext] using hh
  · intro j hj u hu
    have hjn : j < n := by omega
    have ha : j < n+1 := by omega
    have hb : j+1 < n+1 := by omega
    simp only [finiteFreePathExtension,dite_eq_left ha,dite_eq_left hb]
    exact hno ⟨j,hjn⟩ u hu

lemma coalescingPaths_shift_of_no_earlier_meeting {Ω : Type*} {n : ℕ}
    (X : Fin (n+1) → ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (ω : Ω)
    (hno : ∀ i : Fin n, ∀ u, u < s → X i.castSucc u ω ≠ X i.succ u ω) :
    coalescingPaths X (s+t) ω = coalescingPaths (fun i u ω => X i (s+u) ω) t ω :=
  finiteCoalescingPaths_shift_of_no_earlier_meeting X s t (s+t) t ω hno le_rfl le_rfl

/-- The actual first free-collision clock provides the restart condition
pathwise, including simultaneous collisions and a collision exactly at T. -/
lemma coalescingPaths_restart_at_first_collision {Ω : Type*} {n : ℕ}
    (X : Fin n → ℝ≥0 → Ω → ℝ) (T t : ℝ≥0) (ω : Ω) :
    coalescingPaths X (cappedCollisionTime (fun u ω j => X j u ω) T ω+t) ω =
      coalescingPaths (fun i u ω' => X i (cappedCollisionTime (fun v ω j => X j v ω) T ω+u) ω') t ω := by
  cases n with
  | zero => exact funext fun i => i.elim0
  | succ n =>
    apply coalescingPaths_shift_of_no_earlier_meeting
    intro i u hu he
    have hh := injective_before_cappedCollisionTime (fun u ω j => X j u ω) T ω hu
    exact (Fin.castSucc_lt_succ (i := i)).ne (hh he)

end InterlacingDiffusions
