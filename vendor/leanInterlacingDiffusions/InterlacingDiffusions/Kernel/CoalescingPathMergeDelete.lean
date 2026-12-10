module

public import InterlacingDiffusions.Kernel.CoalescingPathMergeRestart
import Mathlib.Tactic

/-! Deleting the later member of an initially coincident adjacent pair from the
actual priority functional. Combined with first-collision restart this is the
pathwise reduction; stochastic strong Markov and surviving-free-path laws are
not consequences of this algebra. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
namespace InterlacingDiffusions

def deleteSuccessorIndex (p k : ℕ) : ℕ := if k ≤ p then k else k+1

lemma priorityCoalescingPath_eq_previous_of_initial {Ω : Type*}
    (X : ℕ → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (p : ℕ) (ω : Ω)
    (he : X p 0 ω = X (p+1) 0 ω) (t : ℝ≥0) :
    priorityCoalescingPath X T (p+1) t ω = priorityCoalescingPath X T p t ω := by
  apply mergeSecondPath_eq_first_of_meeting _ _ T 0 t ω bot_le bot_le
  rwa [priorityCoalescingPath_initial]

lemma priorityCoalescingPath_delete_initial_pair {Ω : Type*}
    (X : ℕ → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (p : ℕ) (ω : Ω)
    (he : X p 0 ω = X (p+1) 0 ω) (k : ℕ) :
    ∀ t, t ≤ T → priorityCoalescingPath X T (deleteSuccessorIndex p k) t ω =
      priorityCoalescingPath (fun j => X (deleteSuccessorIndex p j)) T k t ω := by
  classical
  induction k with
  | zero => simp only [deleteSuccessorIndex,Nat.zero_le,ite_true,priorityCoalescingPath,implies_true]
  | succ k ih =>
    intro t ht
    by_cases hkp : k = p
    · subst k
      have ha : ¬ p+1 ≤ p := by omega
      simp only [deleteSuccessorIndex,ha,ite_false,priorityCoalescingPath]
      apply mergeSecondPath_congr_prefix _ _ _ _ T T t ω ht ht _ (fun _ _ => rfl)
      intro u hu
      apply (priorityCoalescingPath_eq_previous_of_initial X T p ω he u).trans
      simpa only [deleteSuccessorIndex,le_refl,ite_true] using ih u (hu.trans ht)
    · have hs : deleteSuccessorIndex p (k+1) = deleteSuccessorIndex p k+1 := by
        unfold deleteSuccessorIndex
        split_ifs <;> omega
      rw [hs,priorityCoalescingPath,priorityCoalescingPath]
      change mergeSecondPath (priorityCoalescingPath X T (deleteSuccessorIndex p k))
          (X (deleteSuccessorIndex p k+1)) T t ω =
        mergeSecondPath (priorityCoalescingPath (fun j => X (deleteSuccessorIndex p j)) T k)
          (X (deleteSuccessorIndex p (k+1))) T t ω
      rw [hs]
      exact mergeSecondPath_congr_prefix _ _ _ _ T T t ω ht ht
        (fun u hu => ih u (hu.trans ht)) (fun _ _ => rfl)

lemma finiteFreePathExtension_deleteSuccessorIndex {Ω : Type*} {n : ℕ}
    (X : Fin (n+1) → ℝ≥0 → Ω → ℝ) (p : Fin n) :
    (fun j => finiteFreePathExtension X (deleteSuccessorIndex p.val j)) =
      finiteFreePathExtension (fun i => X (p.succ.succAbove i)) := by
  funext j u ω
  by_cases hj : j < n
  · by_cases hjp : j ≤ p.val
    · have ha : j < n+1 := by omega
      have hf : (⟨j,hj⟩ : Fin n).castSucc < p.succ := by
        change j < p.val+1
        omega
      simp only [deleteSuccessorIndex,hjp,ite_true,finiteFreePathExtension,dite_eq_left ha,dite_eq_left hj,
        Fin.succAbove_of_castSucc_lt _ _ hf]
      rfl
    · have ha : j+1 < n+1 := by omega
      have hf : p.succ ≤ (⟨j,hj⟩ : Fin n).castSucc := by
        change p.val+1 ≤ j
        omega
      simp only [deleteSuccessorIndex,hjp,ite_false,finiteFreePathExtension,dite_eq_left ha,dite_eq_left hj,
        Fin.succAbove_of_le_castSucc _ _ hf]
      rfl
  · have hjp : ¬ j ≤ p.val := by omega
    have ha : ¬ j+1 < n+1 := by omega
    simp only [deleteSuccessorIndex,hjp,ite_false,finiteFreePathExtension,dite_eq_right ha,dite_eq_right hj]

lemma coalescingPaths_delete_initial_pair {Ω : Type*} {n : ℕ}
    (X : Fin (n+1) → ℝ≥0 → Ω → ℝ) (p : Fin n) (ω : Ω)
    (he : X p.castSucc 0 ω = X p.succ 0 ω) (t : ℝ≥0) :
    coalescingPaths X t ω ∘ p.succ.succAbove =
      coalescingPaths (fun i => X (p.succ.succAbove i)) t ω := by
  ext i
  have hinit : finiteFreePathExtension X p.val 0 ω = finiteFreePathExtension X (p.val+1) 0 ω := by
    have ha : p.val < n+1 := by omega
    have hb : p.val+1 < n+1 := by omega
    simp only [finiteFreePathExtension,dite_eq_left ha,dite_eq_left hb]
    exact he
  have hh := priorityCoalescingPath_delete_initial_pair (finiteFreePathExtension X) t p.val ω hinit i.val t le_rfl
  rw [finiteFreePathExtension_deleteSuccessorIndex] at hh
  have hval : (p.succ.succAbove i).val = deleteSuccessorIndex p.val i.val := by
    by_cases hi : i.val ≤ p.val
    · have hf : i.castSucc < p.succ := by change i.val < p.val+1; omega
      rw [Fin.succAbove_of_castSucc_lt _ _ hf]
      simp only [Fin.val_castSucc,deleteSuccessorIndex,hi,ite_true]
    · have hf : p.succ ≤ i.castSucc := by change p.val+1 ≤ i.val; omega
      rw [Fin.succAbove_of_le_castSucc _ _ hf]
      simp only [Fin.val_succ,deleteSuccessorIndex,hi,ite_false]
  change priorityCoalescingPath (finiteFreePathExtension X) t (p.succ.succAbove i).val t ω = _
  rw [hval]
  exact hh

/-- Actual pathwise deletion/restart at an identified adjacent first-collision
pair. The surviving future paths are the literal surviving free paths shifted
by the actual clock, with no assumed law for those future paths. -/
lemma coalescingPaths_restart_delete_first_collision {Ω : Type*} {n : ℕ}
    (X : Fin (n+1) → ℝ≥0 → Ω → ℝ) (T t : ℝ≥0) (ω : Ω) (p : Fin n)
    (hp : ω ∈ firstCollisionAdjacentEvent X T p) :
    coalescingPaths X (cappedCollisionTime (fun u ω j => X j u ω) T ω+t) ω ∘ p.succ.succAbove =
      coalescingPaths (fun i u ω' => X (p.succ.succAbove i)
        (cappedCollisionTime (fun v ω j => X j v ω) T ω+u) ω') t ω := by
  rw [coalescingPaths_restart_at_first_collision]
  apply coalescingPaths_delete_initial_pair _ p ω _ t
  simpa only [firstCollisionAdjacentEvent,mem_ofPred_eq,add_zero] using hp

/-- The two coordinates of an initially coincident pair in the actual priority
sample stay equal, without invoking any stochastic law. -/
lemma coalescingPaths_initial_pair_common {Ω : Type*} {n : ℕ}
    (X : Fin (n+1) → ℝ≥0 → Ω → ℝ) (p : Fin n) (ω : Ω)
    (hp : X p.castSucc 0 ω = X p.succ 0 ω) (t : ℝ≥0) :
    coalescingPaths X t ω p.castSucc = coalescingPaths X t ω p.succ := by
  have ha : p.val < n+1 := by omega
  have hb : p.val+1 < n+1 := by omega
  have hh := priorityCoalescingPath_eq_previous_of_initial (finiteFreePathExtension X) t p.val ω ?_ t
  · exact hh.symm
  · simp only [finiteFreePathExtension,dite_eq_left ha,dite_eq_left hb]
    exact hp

/-- Exact threshold recursion into the actual lower-dimensional surviving
free-path functional after first collision. Distributional strong Markov and
scalar transition inputs are still separate hypotheses. -/
lemma coalescingPaths_restart_first_collision_threshold_iff {Ω : Type*} {n : ℕ}
    (X : Fin (n+1) → ℝ≥0 → Ω → ℝ) (T t : ℝ≥0) (ω : Ω) (p : Fin n)
    (hp : ω ∈ firstCollisionAdjacentEvent X T p)
    (v : Fin (n+1) → ℝ) (hv : v p.castSucc ≤ v p.succ) :
    (∀ i, coalescingPaths X (cappedCollisionTime (fun u ω j => X j u ω) T ω+t) ω i ≤ v i) ↔
      ∀ i : Fin n, coalescingPaths (fun i u ω' => X (p.succ.succAbove i)
        (cappedCollisionTime (fun u ω j => X j u ω) T ω+u) ω') t ω i ≤ v (p.succ.succAbove i) := by
  rw [coalescingPaths_restart_at_first_collision]
  have hinit : X p.castSucc (cappedCollisionTime (fun u ω j => X j u ω) T ω+0) ω =
      X p.succ (cappedCollisionTime (fun u ω j => X j u ω) T ω+0) ω := by
    simpa only [firstCollisionAdjacentEvent,mem_ofPred_eq,add_zero] using hp
  have hh := ordered_thresholds_adjacent_coalescence_iff
    (coalescingPaths (fun i u ω' => X i (cappedCollisionTime (fun v ω j => X j v ω) T ω+u) ω') t ω)
    v p (coalescingPaths_initial_pair_common _ p ω hinit t) hv
  have hd := coalescingPaths_delete_initial_pair
    (fun i u ω' => X i (cappedCollisionTime (fun v ω j => X j v ω) T ω+u) ω') p ω hinit t
  constructor
  · intro h i
    rw [← congrFun hd i]
    exact (hh.mp h) i
  · intro h
    apply hh.mpr
    intro i
    have hi := h i
    rw [← congrFun hd i] at hi
    exact hi

end InterlacingDiffusions
