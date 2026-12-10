module

public import InterlacingDiffusions.Kernel.CoalescingPathMergeFinite
import Mathlib.Tactic

/-! Horizon-consistent finite prioritized path coalescence on all nonnegative
times. These are actual continuous adapted common monotone samples, constructed
from actual free paths. No diffusion law, subset consistency, strong Markov
property or coalescing CDF law is inferred from this path functional. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
namespace InterlacingDiffusions

lemma pathMeetingEvent_congr_prefix {Ω : Type*} (X Y A B : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (ω : Ω) (hX : ∀ u, u ≤ T → X u ω = A u ω)
    (hY : ∀ u, u ≤ T → Y u ω = B u ω) :
    ω ∈ pathMeetingEvent X Y T ↔ ω ∈ pathMeetingEvent A B T := by
  constructor <;> rintro ⟨u,hu,he⟩ <;> refine ⟨u,hu,?_⟩
  · rwa [← hX u hu,← hY u hu]
  · rwa [hX u hu,hY u hu]

lemma mergeSecondPath_congr_prefix {Ω : Type*} (X Y A B : ℝ≥0 → Ω → ℝ)
    (S T t : ℝ≥0) (ω : Ω) (hs : t ≤ S) (ht : t ≤ T)
    (hX : ∀ u, u ≤ t → X u ω = A u ω) (hY : ∀ u, u ≤ t → Y u ω = B u ω) :
    mergeSecondPath X Y S t ω = mergeSecondPath A B T t ω := by
  classical
  have he := pathMeetingEvent_congr_prefix X Y A B t ω hX hY
  simp only [mergeSecondPath,min_eq_left hs,min_eq_left ht]
  rw [he,hX t le_rfl,hY t le_rfl]

lemma priorityCoalescingPath_horizon_consistent {Ω : Type*} (X : ℕ → ℝ≥0 → Ω → ℝ)
    (S T : ℝ≥0) (hST : S ≤ T) (k : ℕ) (ω : Ω) :
    ∀ t, t ≤ S → priorityCoalescingPath X S k t ω = priorityCoalescingPath X T k t ω := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    intro t ht
    exact mergeSecondPath_congr_prefix _ _ _ _ S T t ω ht (ht.trans hST)
      (fun u hu => ih u (hu.trans ht)) (fun _ _ => rfl)

lemma finiteCoalescingPaths_horizon_consistent {Ω : Type*} {n : ℕ}
    (X : Fin n → ℝ≥0 → Ω → ℝ) (S T : ℝ≥0) (hST : S ≤ T) (t : ℝ≥0) (ht : t ≤ S) (ω : Ω) :
    finiteCoalescingPaths X S t ω = finiteCoalescingPaths X T t ω := by
  ext i
  exact priorityCoalescingPath_horizon_consistent _ S T hST i.val ω t ht

/-- Uncapped finite prioritized sample: the finite-horizon constructions agree
on overlaps, so evaluating with horizon equal to current time is coherent. -/
def coalescingPaths {Ω : Type*} {n : ℕ} (X : Fin n → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : Fin n → ℝ := finiteCoalescingPaths X t t ω

lemma coalescingPaths_eq_finite {Ω : Type*} {n : ℕ} (X : Fin n → ℝ≥0 → Ω → ℝ)
    (T t : ℝ≥0) (ht : t ≤ T) (ω : Ω) : coalescingPaths X t ω = finiteCoalescingPaths X T t ω :=
  finiteCoalescingPaths_horizon_consistent X t T ht t le_rfl ω

lemma coalescingPaths_initial {Ω : Type*} {n : ℕ} (X : Fin n → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    coalescingPaths X 0 ω = fun i => X i 0 ω := finiteCoalescingPaths_initial X 0 ω

lemma coalescingPaths_continuous {Ω : Type*} {n : ℕ} (X : Fin n → ℝ≥0 → Ω → ℝ)
    (hc : ∀ i ω, Continuous (fun t => X i t ω)) (ω : Ω) : Continuous (fun t => coalescingPaths X t ω) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hh := (finiteCoalescingPaths_continuous X (t+1) hc ω).continuousAt (x := t)
  apply hh.congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds (show t < t+1 by simp)] with s hs
  exact coalescingPaths_eq_finite X (t+1) s hs.le ω

lemma coalescingPaths_stronglyAdapted {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (ℱ : Filtration ℝ≥0 mΩ) (X : Fin n → ℝ≥0 → Ω → ℝ)
    (ha : ∀ i, StronglyAdapted ℱ (X i)) (hc : ∀ i ω, Continuous (fun t => X i t ω)) :
    StronglyAdapted ℱ (coalescingPaths X) := fun t => finiteCoalescingPaths_stronglyAdapted ℱ X t ha hc t

lemma coalescingPaths_monotone {Ω : Type*} {n : ℕ} (X : Fin n → ℝ≥0 → Ω → ℝ)
    (hc : ∀ i ω, Continuous (fun t => X i t ω)) (ω : Ω)
    (h0 : Monotone (fun i => X i 0 ω)) (t : ℝ≥0) : Monotone (coalescingPaths X t ω) :=
  finiteCoalescingPaths_monotone X t hc ω h0 t le_rfl

lemma coalescingPaths_common_after_contact {Ω : Type*} {n : ℕ}
    (X : Fin n → ℝ≥0 → Ω → ℝ) (hc : ∀ i ω, Continuous (fun t => X i t ω)) (ω : Ω)
    (h0 : Monotone (fun i => X i 0 ω)) (i j : Fin n) (hij : i ≤ j) (s t : ℝ≥0) (hst : s ≤ t)
    (he : coalescingPaths X s ω i = coalescingPaths X s ω j) :
    coalescingPaths X t ω i = coalescingPaths X t ω j := by
  have hs := coalescingPaths_eq_finite X t s hst ω
  rw [hs] at he
  exact finiteCoalescingPaths_common_after_contact X t hc ω h0 i j hij s t hst le_rfl he

end InterlacingDiffusions
