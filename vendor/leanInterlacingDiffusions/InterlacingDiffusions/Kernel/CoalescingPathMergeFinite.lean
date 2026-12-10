module

public import InterlacingDiffusions.Kernel.CoalescingPathMerge
public import Mathlib.Order.Fin.Basic
import Mathlib.Tactic

/-! Actual finite prioritized coalescence of continuous adapted real paths.
Each new path joins its already merged left neighbor at first contact. The
construction gives common monotone samples through a supplied finite horizon;
no diffusion law, Markov property, consistency in the horizon, or CDF identity
is inferred from this deterministic path functional. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
namespace InterlacingDiffusions

/-- Prioritized path rule: after first contact the new path follows its already
merged predecessor, and hence every earlier merge of that predecessor. -/
def priorityCoalescingPath {Ω : Type*} (X : ℕ → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    ℕ → ℝ≥0 → Ω → ℝ
  | 0 => X 0
  | k+1 => mergeSecondPath (priorityCoalescingPath X T k) (X (k+1)) T

lemma priorityCoalescingPath_initial {Ω : Type*} (X : ℕ → ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (k : ℕ) (ω : Ω) : priorityCoalescingPath X T k 0 ω = X k 0 ω := by
  cases k with
  | zero => rfl
  | succ k => exact mergeSecondPath_initial _ _ _ _

lemma priorityCoalescingPath_continuous {Ω : Type*} (X : ℕ → ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (hc : ∀ k ω, Continuous (fun t => X k t ω)) (k : ℕ) (ω : Ω) :
    Continuous (fun t => priorityCoalescingPath X T k t ω) := by
  induction k with
  | zero => exact hc 0 ω
  | succ k ih => exact mergeSecondPath_continuous _ _ T ω ih (hc (k+1) ω)

lemma priorityCoalescingPath_stronglyAdapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℕ → ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (ha : ∀ k, StronglyAdapted ℱ (X k)) (hc : ∀ k ω, Continuous (fun t => X k t ω)) (k : ℕ) :
    StronglyAdapted ℱ (priorityCoalescingPath X T k) := by
  induction k with
  | zero => exact ha 0
  | succ k ih => exact mergeSecondPath_stronglyAdapted ℱ _ _ ih (ha (k+1)) (priorityCoalescingPath_continuous X T hc k) (hc (k+1)) T

lemma priorityCoalescingPath_adjacent_ordered {Ω : Type*} (X : ℕ → ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (hc : ∀ k ω, Continuous (fun t => X k t ω)) (k : ℕ) (ω : Ω)
    (h0 : X k 0 ω ≤ X (k+1) 0 ω) (t : ℝ≥0) (ht : t ≤ T) :
    priorityCoalescingPath X T k t ω ≤ priorityCoalescingPath X T (k+1) t ω := by
  apply mergeSecondPath_ordered _ _ T t ω (priorityCoalescingPath_continuous X T hc k ω) (hc (k+1) ω) _ ht
  rwa [priorityCoalescingPath_initial]

lemma priorityCoalescingPath_adjacent_common {Ω : Type*} (X : ℕ → ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (k : ℕ) (ω : Ω) (s t : ℝ≥0) (hst : s ≤ t) (ht : t ≤ T)
    (he : priorityCoalescingPath X T k s ω = priorityCoalescingPath X T (k+1) s ω) :
    priorityCoalescingPath X T k t ω = priorityCoalescingPath X T (k+1) t ω :=
  merged_paths_common_after_contact _ _ T s t ω hst ht he

/-- Extend the given finite free paths only to run the explicit natural-number
recursion. Values past the finite index set never enter any requested sample. -/
def finiteFreePathExtension {Ω : Type*} {n : ℕ} (X : (Fin n) → ℝ≥0 → Ω → ℝ)
    (k : ℕ) : ℝ≥0 → Ω → ℝ := if h : k < n then X ⟨k,h⟩ else fun _ _ => 0

def finiteCoalescingPaths {Ω : Type*} {n : ℕ} (X : (Fin n) → ℝ≥0 → Ω → ℝ)
    (T t : ℝ≥0) (ω : Ω) (i : Fin n) : ℝ :=
  priorityCoalescingPath (finiteFreePathExtension X) T i.val t ω

lemma finiteFreePathExtension_continuous {Ω : Type*} {n : ℕ} (X : (Fin n) → ℝ≥0 → Ω → ℝ)
    (hc : ∀ i ω, Continuous (fun t => X i t ω)) (k : ℕ) (ω : Ω) :
    Continuous (fun t => finiteFreePathExtension X k t ω) := by
  unfold finiteFreePathExtension
  split_ifs with hk
  · exact hc ⟨k,hk⟩ ω
  · exact continuous_const

lemma finiteFreePathExtension_stronglyAdapted {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (ℱ : Filtration ℝ≥0 mΩ) (X : (Fin n) → ℝ≥0 → Ω → ℝ)
    (ha : ∀ i, StronglyAdapted ℱ (X i)) (k : ℕ) : StronglyAdapted ℱ (finiteFreePathExtension X k) := by
  unfold finiteFreePathExtension
  split_ifs with hk
  · exact ha ⟨k,hk⟩
  · exact fun _ => stronglyMeasurable_const

lemma finiteCoalescingPaths_initial {Ω : Type*} {n : ℕ} (X : (Fin n) → ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (ω : Ω) : finiteCoalescingPaths X T 0 ω = fun i => X i 0 ω := by
  ext i
  rw [finiteCoalescingPaths,priorityCoalescingPath_initial]
  simp only [finiteFreePathExtension,dite_eq_left i.isLt,Fin.eta]

lemma finiteCoalescingPaths_continuous {Ω : Type*} {n : ℕ} (X : (Fin n) → ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (hc : ∀ i ω, Continuous (fun t => X i t ω)) (ω : Ω) :
    Continuous (fun t => finiteCoalescingPaths X T t ω) :=
  continuous_pi fun i => priorityCoalescingPath_continuous _ T (finiteFreePathExtension_continuous X hc) i.val ω

lemma finiteCoalescingPaths_stronglyAdapted {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (ℱ : Filtration ℝ≥0 mΩ) (X : (Fin n) → ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (ha : ∀ i, StronglyAdapted ℱ (X i)) (hc : ∀ i ω, Continuous (fun t => X i t ω)) :
    StronglyAdapted ℱ (finiteCoalescingPaths X T) := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  exact (measurable_pi_iff.mpr fun (i : Fin n) => (priorityCoalescingPath_stronglyAdapted ℱ _ T
    (finiteFreePathExtension_stronglyAdapted ℱ X ha) (finiteFreePathExtension_continuous X hc) i.val t).measurable).stronglyMeasurable

/-- Common ordered samples through T from the actual ordered initial sample. -/
lemma finiteCoalescingPaths_monotone {Ω : Type*} {n : ℕ} (X : (Fin n) → ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (hc : ∀ i ω, Continuous (fun t => X i t ω)) (ω : Ω)
    (h0 : Monotone (fun i => X i 0 ω)) (t : ℝ≥0) (ht : t ≤ T) :
    Monotone (finiteCoalescingPaths X T t ω) := by
  cases n with
  | zero => exact fun i => i.elim0
  | succ n =>
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    apply priorityCoalescingPath_adjacent_ordered _ T (finiteFreePathExtension_continuous X hc) i.val ω _ t ht
    have hh := h0 (Fin.castSucc_lt_succ (i := i)).le
    have ha : i.val < n+1 := by omega
    have hb : i.val+1 < n+1 := by omega
    simp only [finiteFreePathExtension,dite_eq_left ha,dite_eq_left hb]
    exact hh

lemma finiteCoalescingPaths_adjacent_common {Ω : Type*} {n : ℕ}
    (X : (Fin (n+1)) → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (i : Fin n) (ω : Ω)
    (s t : ℝ≥0) (hst : s ≤ t) (ht : t ≤ T)
    (he : finiteCoalescingPaths X T s ω i.castSucc = finiteCoalescingPaths X T s ω i.succ) :
    finiteCoalescingPaths X T t ω i.castSucc = finiteCoalescingPaths X T t ω i.succ :=
  priorityCoalescingPath_adjacent_common _ T i.val ω s t hst ht he

/-- Ordered values plus actual adjacent persistence imply persistence of every
coincident pair. This finite-chain lemma contains no stochastic assumption. -/
lemma ordered_adjacent_common_implies_all_pairs {n : ℕ} (y z : Fin (n+1) → ℝ) (hy : Monotone y)
    (hadj : ∀ k : Fin n, y k.castSucc = y k.succ → z k.castSucc = z k.succ) :
    ∀ i j, i ≤ j → y i = y j → z i = z j := by
  intro i j
  induction j using Fin.induction with
  | zero =>
    intro hij _
    have hi : i = 0 := le_antisymm hij bot_le
    simp only [hi]
  | succ j ih =>
    intro hij he
    by_cases hi : i ≤ j.castSucc
    · have h₁ := hy hi
      have h₂ := hy (Fin.castSucc_lt_succ (i := j)).le
      have hp : y i = y j.castSucc := by linarith
      have hn : y j.castSucc = y j.succ := by linarith
      exact (ih hi hp).trans (hadj j hn)
    · have hiEq : i = j.succ := by
        apply Fin.ext
        change i.val = j.val+1
        change i.val ≤ j.val+1 at hij
        change ¬i.val ≤ j.val at hi
        omega
      simp only [hiEq]

/-- Every actual contact in the finite prioritized sample persists through T. -/
lemma finiteCoalescingPaths_common_after_contact {Ω : Type*} {n : ℕ}
    (X : (Fin n) → ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (hc : ∀ i ω, Continuous (fun t => X i t ω)) (ω : Ω) (h0 : Monotone (fun i => X i 0 ω))
    (i j : Fin n) (hij : i ≤ j) (s t : ℝ≥0) (hst : s ≤ t) (ht : t ≤ T)
    (he : finiteCoalescingPaths X T s ω i = finiteCoalescingPaths X T s ω j) :
    finiteCoalescingPaths X T t ω i = finiteCoalescingPaths X T t ω j := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    exact ordered_adjacent_common_implies_all_pairs _ _
      (finiteCoalescingPaths_monotone X T hc ω h0 s (hst.trans ht))
      (fun k hk => finiteCoalescingPaths_adjacent_common X T k ω s t hst ht hk) i j hij he

end InterlacingDiffusions
