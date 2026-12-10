module

public import LaguerreEvolution.Internal.JacobiGapSensor
public import LaguerreEvolution.Internal.JacobiLogVandermondeBounds
import Mathlib.Tactic

/-! Actual closed gap-exit contact, including hits at the terminal cap, and literal log-test contact bounds. -/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

namespace LaguerreGeneral.Internal

lemma boundedClosedExitTime_contact_of_closedPrefixEvent {Ω : Type*}
    (f : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) (hc : Continuous (fun s => f s ω))
    (hh : ω ∈ closedPrefixEvent f T) :
    f (boundedClosedExitTime f T ω) ω ≤ 0 := by
  by_cases hlt : boundedClosedExitTime f T ω < T
  · exact boundedClosedExitTime_touch f T ω hc hlt
  have he : boundedClosedExitTime f T ω=T := le_antisymm (boundedClosedExitTime_le f T ω) (le_of_not_gt hlt)
  obtain ⟨s,hs,hfs⟩ := (closedPrefixEvent_iff f T ω hc).mp hh
  have hle : boundedClosedExitTime f T ω ≤ s :=
    csInf_le ⟨0,fun _ _ => bot_le⟩ (Or.inl ⟨hs,hfs⟩)
  have hst : s=T := le_antisymm hs (he ▸ hle)
  simpa only [he,hst] using hfs
lemma jacobiGapSensor_nonpos_iff (n : ℕ) (η : ℝ) (z : Fin n → ℝ) :
    jacobiGapSensor n η z ≤ 0 ↔ ∃ i j,i ≠ j ∧ |z i-z j| ≤ η := by
  rw [← not_lt,jacobiGapSensor_pos_iff]
  simp only [not_forall,not_lt,exists_prop]
lemma boundedClosedExitTime_nonneg_through {Ω : Type*}
    (f : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) (hc : Continuous (fun s => f s ω))
    (h0 : 0 ≤ f 0 ω) (s : ℝ≥0) (hs : s ≤ boundedClosedExitTime f T ω) :
    0 ≤ f s ω := by
  by_cases hr : boundedClosedExitTime f T ω=0
  · have hs0 : s=0 := le_antisymm (hr ▸ hs) bot_le
    simpa only [hs0] using h0
  have hm : MapsTo (fun r => f r ω) (Ico 0 (boundedClosedExitTime f T ω)) (Ici 0) :=
    fun r hr => (boundedClosedExitTime_before f T ω r hr.2).le
  apply hm.closure_left hc isClosed_Ici
  rw [closure_Ico (Ne.symm hr)]
  exact ⟨bot_le,hs⟩
lemma jacobiGapSensor_nonneg_iff (n : ℕ) (η : ℝ) (z : Fin n → ℝ) :
    0 ≤ jacobiGapSensor n η z ↔ ∀ i j,i ≠ j → η ≤ |z i-z j| := by
  rw [jacobiGapSensor,Finset.le_inf'_iff]
  constructor
  · intro h i j hij
    have hh := h (some (i,j)) (Finset.mem_univ _)
    simpa only [ite_eq_right hij,sub_nonneg] using hh
  · intro h p _hp
    rcases p with _ | ⟨i,j⟩
    · norm_num
    · by_cases hij : i=j
      · simp only [ite_eq_left hij]; norm_num
      · simpa only [ite_eq_right hij,sub_nonneg] using h i j hij
lemma jacobi_gap_closed_exit_pair_contact {Ω : Type*}
    (n : ℕ) (η : ℝ) (X : ℝ≥0 → Ω → Fin n → ℝ) (T : ℝ≥0) (ω : Ω)
    (hc : Continuous (fun s => X s ω))
    (h0 : ∀ i j,i ≠ j → η ≤ |X 0 ω i-X 0 ω j|)
    (hh : ω ∈ closedPrefixEvent (fun t ω => jacobiGapSensor n η (X t ω)) T) :
    ∃ i j,i ≠ j ∧
      |X (boundedClosedExitTime (fun t ω => jacobiGapSensor n η (X t ω)) T ω) ω i-
       X (boundedClosedExitTime (fun t ω => jacobiGapSensor n η (X t ω)) T ω) ω j|=η := by
  let f := fun t ω => jacobiGapSensor n η (X t ω)
  have hfc : Continuous (fun t => f t ω) := (jacobiGapSensor_continuous n η).comp hc
  have hinit : 0 ≤ f 0 ω := (jacobiGapSensor_nonneg_iff n η (X 0 ω)).mpr h0
  have hn := boundedClosedExitTime_nonneg_through f T ω hfc hinit _ le_rfl
  have ht := boundedClosedExitTime_contact_of_closedPrefixEvent f T ω hfc hh
  obtain ⟨i,j,hij,hgap⟩ := (jacobiGapSensor_nonpos_iff n η _).mp ht
  have hl := (jacobiGapSensor_nonneg_iff n η _).mp hn i j hij
  exact ⟨i,j,hij,le_antisymm hgap hl⟩
lemma jacobi_gap_closed_exit_log_upper {Ω : Type*}
    (n : ℕ) (δ η : ℝ) (hδ : 0 < δ) (hδη : δ ≤ η) (hη1 : η ≤ 1)
    (X : ℝ≥0 → Ω → Fin n → ℝ) (T : ℝ≥0) (ω : Ω)
    (hc : Continuous (fun s => X s ω)) (hX : ∀ t,X t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (h0 : ∀ i j,i ≠ j → η ≤ |X 0 ω i-X 0 ω j|)
    (hh : ω ∈ closedPrefixEvent (fun t ω => jacobiGapSensor n η (X t ω)) T) :
    jacobiSmoothLogVandermonde n δ
      (X (boundedClosedExitTime (fun t ω => jacobiGapSensor n η (X t ω)) T ω) ω) ≤ Real.log η := by
  obtain ⟨i,j,hij,hgap⟩ := jacobi_gap_closed_exit_pair_contact n η X T ω hc h0 hh
  have hp := jacobiSmoothLogVandermonde_le_pair n δ hδ (hδη.trans hη1)
    (X (boundedClosedExitTime (fun t ω => jacobiGapSensor n η (X t ω)) T ω) ω) (hX _) i j hij
  have hjet := (jacobiSmoothLogGap_log_jets δ hδ _ (show δ ≤
      |X (boundedClosedExitTime (fun t ω => jacobiGapSensor n η (X t ω)) T ω) ω i-
       X (boundedClosedExitTime (fun t ω => jacobiGapSensor n η (X t ω)) T ω) ω j| by rw [hgap]; exact hδη)).1
  exact hp.trans_eq (hjet.trans (congrArg Real.log hgap))
end LaguerreGeneral.Internal
