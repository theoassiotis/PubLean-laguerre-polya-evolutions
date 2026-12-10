module

public import GLNSpde.Entire.PositiveCanonical
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-! Compact sublevels of the enhanced trace in the positive boundary
topology. This is the state-space part of compact containment. -/

@[expose] public section

open Set Filter Topology
open scoped BigOperators

namespace GLNSpde

open Draft

theorem positiveState_iff_partialSums (v : PositiveData) :
    positiveState v ↔
      orderedNonnegative v.1 ∧ ∀ n, (∑ i ∈ Finset.range n, v.1 i) ≤ v.2 := by
  constructor
  · rintro ⟨hv, hs, hmass⟩
    exact ⟨hv, fun n => (hs.sum_le_tsum (Finset.range n) (fun i _ => hv.2 i)).trans hmass⟩
  · rintro ⟨hv, hs⟩
    have h := summable_of_sum_range_le hv.2 hs
    exact ⟨hv, h, le_of_tendsto h.hasSum.tendsto_sum_nat (Eventually.of_forall hs)⟩

theorem isClosed_positiveStates : IsClosed {v : PositiveData | positiveState v} := by
  have he : {v : PositiveData | positiveState v} =
      {v : PositiveData | Antitone v.1} ∩ {v : PositiveData | ∀ i, 0 ≤ v.1 i} ∩
      {v : PositiveData | ∀ n, (∑ i ∈ Finset.range n, v.1 i) ≤ v.2} := by
    ext v
    exact positiveState_iff_partialSums v
  rw [he]
  apply IsClosed.inter
  · apply IsClosed.inter (isClosed_antitone.preimage continuous_fst)
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const ((continuous_apply i).comp continuous_fst)
  · simp only [ofPred_forall]
    apply isClosed_iInter
    intro n
    exact isClosed_le (continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_fst) continuous_snd

/-- The sets bounded by enhanced mass are compact in the actual
coordinate-plus-mass topology, including points with excess mass. -/
theorem isCompact_positiveMassSublevel (R : ℝ) :
    IsCompact {v : UpsilonPlus | v.val.2 ≤ R} := by
  rw [Subtype.isCompact_iff]
  have he : Subtype.val '' {v : UpsilonPlus | v.val.2 ≤ R} =
      {v : PositiveData | positiveState v} ∩ {v : PositiveData | v.2 ≤ R} := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.property, hw⟩
    · rintro ⟨hv, hmass⟩
      exact ⟨⟨v, hv⟩, hmass, rfl⟩
  rw [he]
  have hpi : IsCompact (Set.pi Set.univ (fun _ : ℕ => Icc (0 : ℝ) R)) := by
    have h : Set.pi Set.univ (fun _ : ℕ => Icc (0 : ℝ) R) =
        {x : ℕ → ℝ | ∀ i, x i ∈ Icc (0 : ℝ) R} := by
      ext x
      simp only [Set.mem_pi, Set.mem_univ, forall_const, Set.mem_ofPred_eq]
    rw [h]
    exact isCompact_pi_infinite (s := fun _ : ℕ => Icc (0 : ℝ) R) (fun _ => isCompact_Icc)
  have hbox : IsCompact (Set.pi Set.univ (fun _ : ℕ => Icc (0 : ℝ) R) ×ˢ Icc (0 : ℝ) R) :=
    hpi.prod isCompact_Icc
  apply hbox.of_isClosed_subset (isClosed_positiveStates.inter (isClosed_le continuous_snd continuous_const))
  rintro v ⟨hv, hR⟩
  have hv' : ∀ i, 0 ≤ v.1 i := hv.1.2
  have hm : 0 ≤ v.2 := (tsum_nonneg hv').trans hv.2.2
  refine ⟨?_, hm, hR⟩
  exact Set.mem_pi.mpr fun i _ =>
    ⟨hv' i, ((hv.2.1.le_tsum i (fun j _ => hv' j)).trans hv.2.2).trans hR⟩

end GLNSpde
