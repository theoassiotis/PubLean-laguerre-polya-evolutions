module

public import InterlacingDiffusions.Kernel.CoalescingPathMergeBeforeCollision
public import InterlacingDiffusions.Kernel.CoalescingCDFEvents
import Mathlib.Tactic

/-! Literal first-collision boundary readouts of the constructed common sample.
The terminal event recursion uses its actual common paths, with no replacement
by a lower-dimensional process law or stochastic restart. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
namespace InterlacingDiffusions

lemma exists_adjacent_eq_of_monotone_not_injective {n : ℕ} (y : Fin (n+1) → ℝ)
    (hy : Monotone y) (hni : ¬ Function.Injective y) : ∃ i : Fin n, y i.castSucc = y i.succ := by
  have hn : ¬ StrictMono y := fun hh => hni hh.injective
  rw [Fin.strictMono_iff_lt_succ] at hn
  obtain ⟨i,hi⟩ := not_forall.mp hn
  exact ⟨i,le_antisymm (hy (Fin.castSucc_lt_succ (i := i)).le) (le_of_not_gt hi)⟩

/-- The actual event identifying an adjacent pair at the capped free first
collision. It is false for all pairs on the no-collision event. -/
def firstCollisionAdjacentEvent {Ω : Type*} {n : ℕ}
    (X : Fin (n+1) → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (i : Fin n) : Set Ω :=
  {ω | X i.castSucc (cappedCollisionTime (fun u ω j => X j u ω) T ω) ω =
    X i.succ (cappedCollisionTime (fun u ω j => X j u ω) T ω) ω}

lemma firstCollisionAdjacentEvent_subset_collisionEvent {Ω : Type*} {n : ℕ}
    (X : Fin (n+1) → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (i : Fin n) :
    firstCollisionAdjacentEvent X T i ⊆ collisionEvent (fun u ω j => X j u ω) T := by
  intro ω hω
  refine ⟨cappedCollisionTime (fun u ω j => X j u ω) T ω,
    cappedCollisionTime_le (fun u ω j => X j u ω) T ω,?_⟩
  intro hinj
  exact (Fin.castSucc_lt_succ (i := i)).ne (hinj hω)

lemma measurableSet_firstCollisionAdjacentEvent {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (ℱ : Filtration ℝ≥0 mΩ) (X : Fin (n+1) → ℝ≥0 → Ω → ℝ)
    (ha : ∀ i, StronglyAdapted ℱ (X i)) (hc : ∀ i ω, Continuous (fun t => X i t ω))
    (T : ℝ≥0) (i : Fin n) : MeasurableSet[ℱ T] (firstCollisionAdjacentEvent X T i) := by
  have haF : StronglyAdapted ℱ (fun t ω j => X j t ω) := by
    intro t
    let : MeasurableSpace Ω := ℱ t
    exact (measurable_pi_iff.mpr fun j => (ha j t).measurable).stronglyMeasurable
  have hcF : ∀ ω, Continuous (fun t => fun j => X j t ω) := fun ω => continuous_pi fun j => hc j ω
  have hτ := cappedCollisionTime_isStoppingTime ℱ (fun t ω j => X j t ω) haF hcF T
  have hval : ∀ j, StronglyMeasurable[ℱ T]
      (fun ω => X j (cappedCollisionTime (fun t ω j => X j t ω) T ω) ω) := by
    intro j
    have hh := stronglyMeasurable_stoppedValue_of_le
      ((ha j).isStronglyProgressive_of_continuous (hc j)) hτ
      (fun ω => WithTop.coe_le_coe.mpr (cappedCollisionTime_le (fun t ω j => X j t ω) T ω))
    unfold stoppedValue at hh
    simpa only [WithTop.untopA_eq_untop WithTop.coe_ne_top,WithTop.untop_coe] using hh
  exact measurableSet_eq_fun (hval i.castSucc).measurable (hval i.succ).measurable

lemma collisionEvent_iff_exists_firstCollisionAdjacentEvent {Ω : Type*} {n : ℕ}
    (X : Fin (n+1) → ℝ≥0 → Ω → ℝ) (hc : ∀ i ω, Continuous (fun t => X i t ω))
    (T : ℝ≥0) (ω : Ω) (h0 : Monotone (fun i => X i 0 ω)) :
    ω ∈ collisionEvent (fun u ω j => X j u ω) T ↔ ∃ i : Fin n, ω ∈ firstCollisionAdjacentEvent X T i := by
  constructor
  · intro hhit
    have hcF : Continuous (fun u => fun i => X i u ω) := continuous_pi fun i => hc i ω
    have hni := not_injective_at_cappedCollisionTime (fun u ω j => X j u ω) T ω hcF hhit
    have hm := coalescingPaths_monotone X hc ω h0 (cappedCollisionTime (fun u ω j => X j u ω) T ω)
    rw [coalescingPaths_at_first_collision] at hm
    exact exists_adjacent_eq_of_monotone_not_injective _ hm hni
  · rintro ⟨i,hi⟩
    exact firstCollisionAdjacentEvent_subset_collisionEvent X T i hi

/-- Deterministic tie-breaking for simultaneous first collisions. Selecting the
least adjacent pair gives disjoint actual events, with no process-law input. -/
def firstCollisionPairEvent {Ω : Type*} {n : ℕ}
    (X : Fin (n+1) → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (i : Fin n) : Set Ω :=
  {ω | ω ∈ firstCollisionAdjacentEvent X T i ∧
    ∀ j, j < i → ω ∉ firstCollisionAdjacentEvent X T j}

lemma measurableSet_firstCollisionPairEvent {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (ℱ : Filtration ℝ≥0 mΩ) (X : Fin (n+1) → ℝ≥0 → Ω → ℝ)
    (ha : ∀ i, StronglyAdapted ℱ (X i)) (hc : ∀ i ω, Continuous (fun t => X i t ω))
    (T : ℝ≥0) (i : Fin n) : MeasurableSet[ℱ T] (firstCollisionPairEvent X T i) := by
  have hh : MeasurableSet[ℱ T] (⋂ j : Fin n, ⋂ (_ : j < i), (firstCollisionAdjacentEvent X T j)ᶜ) :=
    MeasurableSet.iInter fun j => MeasurableSet.iInter fun (_ : j < i) =>
      (measurableSet_firstCollisionAdjacentEvent ℱ X ha hc T j).compl
  have heq : {ω | ∀ j, j < i → ω ∉ firstCollisionAdjacentEvent X T j} =
      ⋂ j : Fin n, ⋂ (_ : j < i), (firstCollisionAdjacentEvent X T j)ᶜ := by
    ext ω
    simp only [mem_ofPred_eq,mem_iInter,mem_compl_iff]
  have hm : MeasurableSet[ℱ T] {ω | ∀ j, j < i → ω ∉ firstCollisionAdjacentEvent X T j} := by
    rw [heq]
    exact hh
  exact (measurableSet_firstCollisionAdjacentEvent ℱ X ha hc T i).inter hm

lemma firstCollisionPairEvent_unique {Ω : Type*} {n : ℕ}
    (X : Fin (n+1) → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) (i j : Fin n)
    (hi : ω ∈ firstCollisionPairEvent X T i) (hj : ω ∈ firstCollisionPairEvent X T j) : i = j := by
  exact le_antisymm (le_of_not_gt fun hh => hi.2 j hh hj.1)
    (le_of_not_gt fun hh => hj.2 i hh hi.1)

lemma collisionEvent_iff_exists_unique_firstCollisionPairEvent {Ω : Type*} {n : ℕ}
    (X : Fin (n+1) → ℝ≥0 → Ω → ℝ) (hc : ∀ i ω, Continuous (fun t => X i t ω))
    (T : ℝ≥0) (ω : Ω) (h0 : Monotone (fun i => X i 0 ω)) :
    ω ∈ collisionEvent (fun u ω j => X j u ω) T ↔ ∃! i : Fin n, ω ∈ firstCollisionPairEvent X T i := by
  classical
  constructor
  · intro hhit
    obtain ⟨i,hi⟩ := (collisionEvent_iff_exists_firstCollisionAdjacentEvent X hc T ω h0).mp hhit
    let S : Finset (Fin n) := Finset.univ.filter (fun i => ω ∈ firstCollisionAdjacentEvent X T i)
    have hS : S.Nonempty := ⟨i,by simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]; exact hi⟩
    have hmin : ω ∈ firstCollisionAdjacentEvent X T (S.min' hS) :=
      (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    have hm : ω ∈ firstCollisionPairEvent X T (S.min' hS) := by
      refine ⟨hmin,?_⟩
      intro j hj hmem
      have hle := Finset.min'_le S j (by simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]; exact hmem)
      exact (not_le_of_gt hj) hle
    exact ⟨S.min' hS,hm,fun j hj => firstCollisionPairEvent_unique X T ω j _ hj hm⟩
  · rintro ⟨i,hi,_⟩
    exact firstCollisionAdjacentEvent_subset_collisionEvent X T i hi.1

lemma coalescingPaths_first_collision_threshold_recursion {Ω : Type*} {n : ℕ}
    (X : Fin (n+1) → ℝ≥0 → Ω → ℝ) (hc : ∀ i ω, Continuous (fun t => X i t ω))
    (T t : ℝ≥0) (ω : Ω) (h0 : Monotone (fun i => X i 0 ω)) (i : Fin n)
    (ht : cappedCollisionTime (fun u ω j => X j u ω) T ω ≤ t)
    (hi : ω ∈ firstCollisionAdjacentEvent X T i) (v : Fin (n+1) → ℝ) (hv : v i.castSucc ≤ v i.succ) :
    (∀ k, coalescingPaths X t ω k ≤ v k) ↔
      ∀ k : Fin n, coalescingPaths X t ω (i.succ.succAbove k) ≤ v (i.succ.succAbove k) := by
  apply ordered_thresholds_adjacent_coalescence_iff _ v i _ hv
  exact coalescingPaths_common_from_first_collision X hc T ω h0 i.castSucc i.succ
    (Fin.castSucc_lt_succ (i := i)).le t ht hi

/-- Partition-ready actual event identity on an identified first-collision
pair. A lower-dimensional diffusion law remains a separate hypothesis. -/
lemma coalescingPaths_first_collision_threshold_event {Ω : Type*} {n : ℕ}
    (X : Fin (n+1) → ℝ≥0 → Ω → ℝ) (hc : ∀ i ω, Continuous (fun t => X i t ω))
    (T : ℝ≥0) (h0 : ∀ ω, Monotone (fun i => X i 0 ω)) (i : Fin n)
    (v : Fin (n+1) → ℝ) (hv : v i.castSucc ≤ v i.succ) :
    firstCollisionAdjacentEvent X T i ∩ coalescingThresholdEvent (coalescingPaths X T) v =
      firstCollisionAdjacentEvent X T i ∩ coalescingThresholdEvent
        (fun ω => coalescingPaths X T ω ∘ i.succ.succAbove) (v ∘ i.succ.succAbove) := by
  ext ω
  constructor <;> intro hh <;> refine ⟨hh.1,?_⟩
  · exact (coalescingPaths_first_collision_threshold_recursion X hc T T ω (h0 ω) i
      (cappedCollisionTime_le _ _ _) hh.1 v hv).mp hh.2
  · exact (coalescingPaths_first_collision_threshold_recursion X hc T T ω (h0 ω) i
      (cappedCollisionTime_le _ _ _) hh.1 v hv).mpr hh.2

lemma coalescingPaths_first_collision_CDFDet_recursion {Ω : Type*} {n : ℕ}
    (X : Fin (n+1) → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) (i : Fin n)
    (hi : ω ∈ firstCollisionAdjacentEvent X T i) (F : ℝ → ℝ → ℝ) (v : Fin (n+1) → ℝ) :
    coalescingCDFDet F (coalescingPaths X (cappedCollisionTime (fun u ω j => X j u ω) T ω) ω) v =
      coalescingCDFDet F
        ((coalescingPaths X (cappedCollisionTime (fun u ω j => X j u ω) T ω) ω) ∘ i.succ.succAbove)
        (v ∘ i.succ.succAbove) := by
  apply coalescingCDFDet_adjacent_collision F _ v i
  rw [coalescingPaths_at_first_collision]
  exact hi

/-- Exact actual terminal-event recursion, separated into no collision and the
unique least adjacent first-collision pair. The reduced terminal sample is a
literal deletion of the constructed sample, not an assumed lower-dimensional
Markov process. -/
lemma coalescingPaths_terminal_threshold_decomposition {Ω : Type*} {n : ℕ}
    (X : Fin (n+1) → ℝ≥0 → Ω → ℝ) (hc : ∀ i ω, Continuous (fun t => X i t ω))
    (T : ℝ≥0) (h0 : ∀ ω, Monotone (fun i => X i 0 ω))
    (v : Fin (n+1) → ℝ) (hv : Monotone v) :
    coalescingThresholdEvent (coalescingPaths X T) v =
      ((collisionEvent (fun u ω j => X j u ω) T)ᶜ ∩
        coalescingThresholdEvent (fun ω i => X i T ω) v) ∪
      ⋃ i : Fin n, firstCollisionPairEvent X T i ∩
        coalescingThresholdEvent (fun ω => coalescingPaths X T ω ∘ i.succ.succAbove)
          (v ∘ i.succ.succAbove) := by
  ext ω
  by_cases hh : ω ∈ collisionEvent (fun u ω j => X j u ω) T
  · obtain ⟨i,hi,_⟩ := (collisionEvent_iff_exists_unique_firstCollisionPairEvent X hc T ω (h0 ω)).mp hh
    constructor
    · intro hterm
      refine Or.inr (mem_iUnion.mpr ⟨i,hi,?_⟩)
      exact (coalescingPaths_first_collision_threshold_recursion X hc T T ω (h0 ω) i
        (cappedCollisionTime_le _ _ _) hi.1 v (hv (Fin.castSucc_lt_succ (i := i)).le)).mp hterm
    · rintro (hn | hr)
      · exact False.elim (hn.1 hh)
      · obtain ⟨j,hj,hterm⟩ := mem_iUnion.mp hr
        exact (coalescingPaths_first_collision_threshold_recursion X hc T T ω (h0 ω) j
          (cappedCollisionTime_le _ _ _) hj.1 v (hv (Fin.castSucc_lt_succ (i := j)).le)).mpr hterm
  · have hfree : coalescingPaths X T ω = fun i => X i T ω := by
      apply coalescingPaths_eq_free_of_no_earlier_meeting X T ω
      intro i u hu he
      apply hh
      refine ⟨u,hu.le,?_⟩
      intro hinj
      exact (Fin.castSucc_lt_succ (i := i)).ne (hinj he)
    constructor
    · intro hterm
      refine Or.inl ⟨hh,?_⟩
      change ∀ i, X i T ω ≤ v i
      change ∀ i, coalescingPaths X T ω i ≤ v i at hterm
      rw [hfree] at hterm
      exact hterm
    · rintro (hn | hr)
      · change ∀ i, coalescingPaths X T ω i ≤ v i
        rw [hfree]
        exact hn.2
      · obtain ⟨i,hi,_⟩ := mem_iUnion.mp hr
        exact False.elim (hh (firstCollisionAdjacentEvent_subset_collisionEvent X T i hi.1))

end InterlacingDiffusions
