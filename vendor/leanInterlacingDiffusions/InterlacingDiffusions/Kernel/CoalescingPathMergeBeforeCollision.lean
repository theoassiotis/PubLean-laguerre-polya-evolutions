module

public import InterlacingDiffusions.Kernel.CoalescingPathMergeGlobal
import Mathlib.Tactic

/-! The actual prioritized sample equals its free sample up to and including
first collision. At contact the deletion of a repeated coordinate agrees
literally with the actual collision boundary. The law of the surviving sample
and a strong Markov restart are separate stochastic prerequisites. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
namespace InterlacingDiffusions

/-- No earlier adjacent free contact implies exact free evolution at this time,
including a possible first contact at the time itself. -/
lemma priorityCoalescingPath_eq_free_of_no_earlier_meeting {Ω : Type*}
    (X : ℕ → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (k : ℕ) (ω : Ω) :
    ∀ t, (∀ j, j < k → ∀ u, u < t → X j u ω ≠ X (j+1) u ω) →
      priorityCoalescingPath X T k t ω = X k t ω := by
  classical
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    intro t hno
    have hp : ∀ u, u ≤ t → priorityCoalescingPath X T k u ω = X k u ω := by
      intro u hu
      apply ih u
      intro j hj v hv
      exact hno j (by omega) v (hv.trans_le hu)
    change mergeSecondPath (priorityCoalescingPath X T k) (X (k+1)) T t ω = _
    unfold mergeSecondPath
    split_ifs with hhit
    · obtain ⟨u,hu,he⟩ := hhit
      have hut : u ≤ t := hu.trans (min_le_left _ _)
      have hue : u = t := by
        by_contra hne
        have hlt := lt_of_le_of_ne hut hne
        exact hno k (by omega) u hlt ((hp u hut).symm.trans he)
      subst u
      exact he
    · rfl

lemma finiteCoalescingPaths_eq_free_of_no_earlier_meeting {Ω : Type*} {n : ℕ}
    (X : Fin (n+1) → ℝ≥0 → Ω → ℝ) (T t : ℝ≥0) (ω : Ω)
    (hno : ∀ i : Fin n, ∀ u, u < t → X i.castSucc u ω ≠ X i.succ u ω) :
    finiteCoalescingPaths X T t ω = fun i => X i t ω := by
  ext i
  have hh := priorityCoalescingPath_eq_free_of_no_earlier_meeting
    (finiteFreePathExtension X) T i.val ω t ?_
  · simpa only [finiteCoalescingPaths,finiteFreePathExtension,dite_eq_left i.isLt,Fin.eta] using hh
  · intro j hj u hu
    have hjn : j < n := by omega
    have ha : j < n+1 := by omega
    have hb : j+1 < n+1 := by omega
    have hh := hno ⟨j,hjn⟩ u hu
    simp only [finiteFreePathExtension,dite_eq_left ha,dite_eq_left hb]
    exact hh

lemma coalescingPaths_eq_free_of_no_earlier_meeting {Ω : Type*} {n : ℕ}
    (X : Fin (n+1) → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω)
    (hno : ∀ i : Fin n, ∀ u, u < t → X i.castSucc u ω ≠ X i.succ u ω) :
    coalescingPaths X t ω = fun i => X i t ω :=
  finiteCoalescingPaths_eq_free_of_no_earlier_meeting X t t ω hno

/-- Exact identity through the actual capped free-collision clock; this does
not require replacing the free paths by a conjectured coalescing law. -/
lemma coalescingPaths_eq_free_through_cappedCollisionTime {Ω : Type*} {n : ℕ}
    (X : Fin n → ℝ≥0 → Ω → ℝ) (T t : ℝ≥0) (ω : Ω)
    (ht : t ≤ cappedCollisionTime (fun u ω i => X i u ω) T ω) :
    coalescingPaths X t ω = fun i => X i t ω := by
  cases n with
  | zero => exact funext (fun i => i.elim0)
  | succ n =>
    apply coalescingPaths_eq_free_of_no_earlier_meeting X t ω
    intro i u hu he
    have hh := injective_before_cappedCollisionTime (fun u ω i => X i u ω) T ω (hu.trans_le ht)
    exact (Fin.castSucc_lt_succ (i := i)).ne (hh he)

/-- The actual collision boundary sample is exactly the free collision sample.
A deleted coordinate therefore has its literal free value, without a law claim. -/
lemma coalescingPaths_at_first_collision {Ω : Type*} {n : ℕ}
    (X : Fin n → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    coalescingPaths X (cappedCollisionTime (fun u ω i => X i u ω) T ω) ω =
      fun i => X i (cappedCollisionTime (fun u ω i => X i u ω) T ω) ω :=
  coalescingPaths_eq_free_through_cappedCollisionTime X T _ ω le_rfl

/-- Contact at the first collision persists in the actual common sample. -/
lemma coalescingPaths_common_from_first_collision {Ω : Type*} {n : ℕ}
    (X : Fin n → ℝ≥0 → Ω → ℝ) (hc : ∀ i ω, Continuous (fun t => X i t ω))
    (T : ℝ≥0) (ω : Ω) (h0 : Monotone (fun i => X i 0 ω))
    (i j : Fin n) (hij : i ≤ j) (t : ℝ≥0)
    (ht : cappedCollisionTime (fun u ω i => X i u ω) T ω ≤ t)
    (he : X i (cappedCollisionTime (fun u ω i => X i u ω) T ω) ω =
      X j (cappedCollisionTime (fun u ω i => X i u ω) T ω) ω) :
    coalescingPaths X t ω i = coalescingPaths X t ω j := by
  apply coalescingPaths_common_after_contact X hc ω h0 i j hij _ t ht
  rw [coalescingPaths_at_first_collision]
  exact he

end InterlacingDiffusions
