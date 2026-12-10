module

public import InterlacingDiffusions.Kernel.KilledKarlinMcGregorPaths
public import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic

/-! Actual deterministic merging of two continuous adapted real paths on a
finite horizon. The first meeting clock is infinity if no meeting occurs;
there is no artificial terminal-time jump. This path-functional construction
asserts no diffusion coefficient, Markov property or coalescing CDF law. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open LaguerreGeneral.Internal
open scoped NNReal ENNReal Topology
namespace InterlacingDiffusions

/-- Actual meeting event, including a meeting exactly at the finite horizon. -/
def pathMeetingEvent {Ω : Type*} (X Y : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) : Set Ω :=
  {ω | ∃ s, s ≤ T ∧ X s ω = Y s ω}

def cappedPathMeetingTime {Ω : Type*} (X Y : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  boundedClosedExitTime (fun t ω => (Y t ω-X t ω)^2) T ω

/-- Honest finite-horizon first meeting: infinity on paths with no hit. -/
def pathMeetingTime {Ω : Type*} (X Y : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) : WithTop ℝ≥0 :=
  by classical exact if ω ∈ pathMeetingEvent X Y T then (cappedPathMeetingTime X Y T ω : WithTop ℝ≥0) else ⊤

lemma pathMeetingEvent_mono {Ω : Type*} (X Y : ℝ≥0 → Ω → ℝ) {S T : ℝ≥0} (hST : S ≤ T) :
    pathMeetingEvent X Y S ⊆ pathMeetingEvent X Y T := by
  rintro ω ⟨s,hs,he⟩
  exact ⟨s,hs.trans hST,he⟩

lemma pathMeetingEvent_eq_closedPrefixEvent {Ω : Type*} (X Y : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (hcX : ∀ ω, Continuous (fun t => X t ω)) (hcY : ∀ ω, Continuous (fun t => Y t ω)) :
    pathMeetingEvent X Y T = closedPrefixEvent (fun t ω => (Y t ω-X t ω)^2) T := by
  ext ω
  rw [closedPrefixEvent_iff _ T ω (((hcY ω).sub (hcX ω)).pow 2)]
  simp only [pathMeetingEvent,mem_ofPred_eq,sq_nonpos_iff,sub_eq_zero,eq_comm]

lemma measurableSet_pathMeetingEvent {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (X Y : ℝ≥0 → Ω → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hcX : ∀ ω, Continuous (fun t => X t ω)) (hcY : ∀ ω, Continuous (fun t => Y t ω)) (T : ℝ≥0) :
    MeasurableSet[ℱ T] (pathMeetingEvent X Y T) := by
  rw [pathMeetingEvent_eq_closedPrefixEvent X Y T hcX hcY]
  exact closedPrefixEvent_measurable ℱ _ (fun t => ((hYa t).sub (hXa t)).pow 2) T

lemma cappedPathMeetingTime_le {Ω : Type*} (X Y : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    cappedPathMeetingTime X Y T ω ≤ T := boundedClosedExitTime_le _ _ _

lemma cappedPathMeetingTime_le_of_meeting {Ω : Type*} (X Y : ℝ≥0 → Ω → ℝ)
    (T s : ℝ≥0) (ω : Ω) (hs : s ≤ T) (he : X s ω = Y s ω) :
    cappedPathMeetingTime X Y T ω ≤ s := by
  apply csInf_le ⟨0,fun _ _ => bot_le⟩
  refine Or.inl ⟨hs,?_⟩
  change (Y s ω-X s ω)^2 ≤ 0
  simp only [he,sub_self,zero_pow (by decide : 2 ≠ 0),le_refl]

lemma meeting_at_cappedPathMeetingTime {Ω : Type*} (X Y : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (ω : Ω) (hcX : Continuous (fun t => X t ω)) (hcY : Continuous (fun t => Y t ω))
    (hhit : ω ∈ pathMeetingEvent X Y T) :
    X (cappedPathMeetingTime X Y T ω) ω = Y (cappedPathMeetingTime X Y T ω) ω := by
  by_cases hlt : cappedPathMeetingTime X Y T ω < T
  · have hh := boundedClosedExitTime_touch (fun t ω => (Y t ω-X t ω)^2) T ω ((hcY.sub hcX).pow 2) hlt
    change (Y (cappedPathMeetingTime X Y T ω) ω-X (cappedPathMeetingTime X Y T ω) ω)^2 ≤ 0 at hh
    have hz := le_antisymm hh (sq_nonneg _)
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hz)).symm
  · have hτ : cappedPathMeetingTime X Y T ω = T :=
      le_antisymm (cappedPathMeetingTime_le X Y T ω) (le_of_not_gt hlt)
    obtain ⟨s,hs,he⟩ := hhit
    have hTs : T ≤ s := hτ ▸ cappedPathMeetingTime_le_of_meeting X Y T s ω hs he
    have hsT : s = T := le_antisymm hs hTs
    simpa only [hτ,hsT] using he

/-- The honest clock is exactly detected by meeting before min(s,T). -/
lemma pathMeetingTime_le_iff {Ω : Type*} (X Y : ℝ≥0 → Ω → ℝ) (T s : ℝ≥0) (ω : Ω)
    (hcX : Continuous (fun t => X t ω)) (hcY : Continuous (fun t => Y t ω)) :
    pathMeetingTime X Y T ω ≤ (s : WithTop ℝ≥0) ↔ ω ∈ pathMeetingEvent X Y (min s T) := by
  classical
  by_cases hh : ω ∈ pathMeetingEvent X Y T
  · rw [pathMeetingTime,ite_eq_left hh,WithTop.coe_le_coe]
    constructor
    · intro hs
      exact ⟨_,le_min hs (cappedPathMeetingTime_le X Y T ω),meeting_at_cappedPathMeetingTime X Y T ω hcX hcY hh⟩
    · rintro ⟨u,hu,he⟩
      exact (cappedPathMeetingTime_le_of_meeting X Y T u ω (le_min_iff.mp hu).2 he).trans (le_min_iff.mp hu).1
  · rw [pathMeetingTime,ite_eq_right hh]
    constructor
    · intro hs
      exact False.elim (WithTop.not_top_le_coe _ hs)
    · intro hs
      exact False.elim (hh (pathMeetingEvent_mono X Y (min_le_right s T) hs))

lemma pathMeetingTime_isStoppingTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (X Y : ℝ≥0 → Ω → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hcX : ∀ ω, Continuous (fun t => X t ω)) (hcY : ∀ ω, Continuous (fun t => Y t ω)) (T : ℝ≥0) :
    IsStoppingTime ℱ (pathMeetingTime X Y T) := by
  intro s
  have he : {ω | pathMeetingTime X Y T ω ≤ (s : WithTop ℝ≥0)} = pathMeetingEvent X Y (min s T) := by
    ext ω
    exact pathMeetingTime_le_iff X Y T s ω (hcX ω) (hcY ω)
  rw [he]
  exact ℱ.mono (min_le_left s T) _ (measurableSet_pathMeetingEvent ℱ X Y hXa hYa hcX hcY (min s T))

/-- The merged second path follows its original path until the actual first
meeting, and follows the first path thereafter. -/
def mergeSecondPath {Ω : Type*} (X Y : ℝ≥0 → Ω → ℝ) (T t : ℝ≥0) (ω : Ω) : ℝ :=
  by classical exact if ω ∈ pathMeetingEvent X Y (min t T) then X t ω else Y t ω

lemma mergeSecondPath_initial {Ω : Type*} (X Y : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    mergeSecondPath X Y T 0 ω = Y 0 ω := by
  classical
  unfold mergeSecondPath
  split_ifs with hh
  · obtain ⟨s,hs,he⟩ := hh
    have hs0 : s = 0 := le_antisymm (by simpa using hs) bot_le
    simpa only [hs0] using he
  · rfl

lemma mergeSecondPath_eq_first_of_meeting {Ω : Type*} (X Y : ℝ≥0 → Ω → ℝ)
    (T s t : ℝ≥0) (ω : Ω) (hs : s ≤ t) (hsT : s ≤ T) (he : X s ω = Y s ω) :
    mergeSecondPath X Y T t ω = X t ω := by
  classical
  unfold mergeSecondPath
  exact ite_eq_left ⟨s,le_min hs hsT,he⟩

lemma mergeSecondPath_stronglyAdapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (X Y : ℝ≥0 → Ω → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hcX : ∀ ω, Continuous (fun t => X t ω)) (hcY : ∀ ω, Continuous (fun t => Y t ω)) (T : ℝ≥0) :
    StronglyAdapted ℱ (mergeSecondPath X Y T) := by
  intro t
  exact (hXa t).piecewise (ℱ.mono (min_le_left t T) _
    (measurableSet_pathMeetingEvent ℱ X Y hXa hYa hcX hcY (min t T))) (hYa t)

lemma mergeSecondPath_continuous {Ω : Type*} (X Y : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω)
    (hcX : Continuous (fun t => X t ω)) (hcY : Continuous (fun t => Y t ω)) :
    Continuous (fun t => mergeSecondPath X Y T t ω) := by
  classical
  by_cases hh : ω ∈ pathMeetingEvent X Y T
  · have hτeq := meeting_at_cappedPathMeetingTime X Y T ω hcX hcY hh
    have he : (fun t => mergeSecondPath X Y T t ω) =
        (fun t => if cappedPathMeetingTime X Y T ω ≤ t then X t ω else Y t ω) := by
      funext t
      have hi := pathMeetingTime_le_iff X Y T t ω hcX hcY
      rw [pathMeetingTime,ite_eq_left hh,WithTop.coe_le_coe] at hi
      simp only [mergeSecondPath,← hi]
    rw [he]
    exact hcX.if_le hcY continuous_const continuous_id (fun t ht => ht ▸ hτeq)
  · have he : (fun t => mergeSecondPath X Y T t ω) = (fun t => Y t ω) := by
      funext t
      unfold mergeSecondPath
      exact ite_eq_right (fun h => hh (pathMeetingEvent_mono X Y (min_le_right t T) h))
    exact he.symm ▸ hcY

lemma pathMeetingTime_measurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (X Y : ℝ≥0 → Ω → ℝ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hcX : ∀ ω, Continuous (fun t => X t ω)) (hcY : ∀ ω, Continuous (fun t => Y t ω)) (T : ℝ≥0) :
    Measurable (pathMeetingTime X Y T) :=
  (pathMeetingTime_isStoppingTime ℱ X Y hXa hYa hcX hcY T).measurable'

lemma mergeSecondPath_eq_second_before {Ω : Type*} (X Y : ℝ≥0 → Ω → ℝ)
    (T t : ℝ≥0) (ω : Ω) (hcX : Continuous (fun s => X s ω)) (hcY : Continuous (fun s => Y s ω))
    (ht : (t : WithTop ℝ≥0) < pathMeetingTime X Y T ω) :
    mergeSecondPath X Y T t ω = Y t ω := by
  classical
  unfold mergeSecondPath
  apply ite_eq_right
  intro hh
  exact (not_le_of_gt ht) ((pathMeetingTime_le_iff X Y T t ω hcX hcY).mpr hh)

lemma mergeSecondPath_eq_first_after {Ω : Type*} (X Y : ℝ≥0 → Ω → ℝ)
    (T t : ℝ≥0) (ω : Ω) (hcX : Continuous (fun s => X s ω)) (hcY : Continuous (fun s => Y s ω))
    (ht : pathMeetingTime X Y T ω ≤ (t : WithTop ℝ≥0)) :
    mergeSecondPath X Y T t ω = X t ω := by
  classical
  unfold mergeSecondPath
  exact ite_eq_left ((pathMeetingTime_le_iff X Y T t ω hcX hcY).mp ht)

lemma strict_order_before_meeting {Ω : Type*} (X Y : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω)
    (hcX : Continuous (fun s => X s ω)) (hcY : Continuous (fun s => Y s ω))
    (h0 : X 0 ω < Y 0 ω) (hno : ω ∉ pathMeetingEvent X Y t) : X t ω < Y t ω := by
  by_contra! hbad
  let g := fun s => Y s ω-X s ω
  have hgc : Continuous g := hcY.sub hcX
  have hg0 : 0 < g 0 := sub_pos.mpr h0
  have hgt : g t ≤ 0 := sub_nonpos.mpr hbad
  obtain ⟨s,hs,hgs⟩ := intermediate_value_Icc' (show (0 : ℝ≥0) ≤ t from bot_le) hgc.continuousOn ⟨hgt,hg0.le⟩
  exact hno ⟨s,hs.2,(sub_eq_zero.mp hgs).symm⟩

/-- Ordered starting paths stay ordered after actual merging, even when their
free continuations would cross. Equality at the initial time is allowed. -/
lemma mergeSecondPath_ordered {Ω : Type*} (X Y : ℝ≥0 → Ω → ℝ) (T t : ℝ≥0) (ω : Ω)
    (hcX : Continuous (fun s => X s ω)) (hcY : Continuous (fun s => Y s ω))
    (h0 : X 0 ω ≤ Y 0 ω) (ht : t ≤ T) : X t ω ≤ mergeSecondPath X Y T t ω := by
  classical
  unfold mergeSecondPath
  rw [min_eq_left ht]
  by_cases hh : ω ∈ pathMeetingEvent X Y t
  · rw [ite_eq_left hh]
  · rw [ite_eq_right hh]
    have hlt : X 0 ω < Y 0 ω := by
      by_contra! hbad
      exact hh ⟨0,bot_le,le_antisymm h0 hbad⟩
    exact (strict_order_before_meeting X Y t ω hcX hcY hlt hh).le

lemma merged_paths_equal_iff_meeting {Ω : Type*} (X Y : ℝ≥0 → Ω → ℝ) (T t : ℝ≥0) (ω : Ω)
    (ht : t ≤ T) : X t ω = mergeSecondPath X Y T t ω ↔ ω ∈ pathMeetingEvent X Y t := by
  classical
  unfold mergeSecondPath
  rw [min_eq_left ht]
  by_cases hh : ω ∈ pathMeetingEvent X Y t
  · simp [hh]
  · rw [ite_eq_right hh]
    constructor
    · intro he
      exact False.elim (hh ⟨t,le_rfl,he⟩)
    · exact False.elim ∘ hh

/-- Any contact of the actual merged pair persists through the supplied
finite horizon. This is a pathwise property, not a Markov-law claim. -/
lemma merged_paths_common_after_contact {Ω : Type*} (X Y : ℝ≥0 → Ω → ℝ) (T s t : ℝ≥0) (ω : Ω)
    (hst : s ≤ t) (htT : t ≤ T) (he : X s ω = mergeSecondPath X Y T s ω) :
    X t ω = mergeSecondPath X Y T t ω := by
  apply (merged_paths_equal_iff_meeting X Y T t ω htT).mpr
  exact pathMeetingEvent_mono X Y hst
    ((merged_paths_equal_iff_meeting X Y T s ω (hst.trans htT)).mp he)

end InterlacingDiffusions
