module

public import InterlacingDiffusions.Geometry
public import Mathlib.Topology.LocallyClosed
public import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Tactic

/-! The live carriers used for continuous determining tests retain weak
reflection inequalities and remove killed Y collisions. The two physical
one-coordinate domains determine which endpoint values belong to the carrier. -/

@[expose] public section
open Set MeasureTheory TopologicalSpace

namespace InterlacingDiffusions

private theorem isOpen_liveStrictChamber (n : ℕ) : IsOpen (strictChamber n) := by
  unfold strictChamber StrictMono
  simp only [ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  by_cases h : i < j
  · have ho : IsOpen {x : Fin n → ℝ | x i < x j} :=
      isOpen_lt (continuous_apply i) (continuous_apply j)
    simpa [h] using ho
  · simp [h]

theorem isClosed_unequalInterlacing (n : ℕ) :
    IsClosed {z : (Fin (n + 1) → ℝ) × (Fin n → ℝ) | unequalInterlaces z.1 z.2} := by
  simp only [unequalInterlaces, lower, upper, ofPred_forall, ofPred_and]
  apply isClosed_iInter
  intro i
  exact (isClosed_le ((continuous_apply i.castSucc).comp continuous_fst)
    ((continuous_apply i).comp continuous_snd)).inter
    (isClosed_le ((continuous_apply i).comp continuous_snd)
      ((continuous_apply i.succ).comp continuous_fst))

theorem isClosed_equalInterlacing (n : ℕ) :
    IsClosed {z : (Fin n → ℝ) × (Fin n → ℝ) | equalInterlaces z.1 z.2} := by
  simp only [equalInterlaces, ofPred_and, ofPred_forall]
  apply IsClosed.inter
  · exact isClosed_iInter fun i => isClosed_le ((continuous_apply i).comp continuous_snd)
      ((continuous_apply i).comp continuous_fst)
  · refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
    by_cases h : i.val + 1 = j.val
    · have hc : IsClosed {z : (Fin n → ℝ) × (Fin n → ℝ) | z.1 i ≤ z.2 j} :=
        isClosed_le ((continuous_apply i).comp continuous_fst)
          ((continuous_apply j).comp continuous_snd)
      simpa [h] using hc
    · simp [h]

theorem isClosed_greaterYInterlacing (n : ℕ) :
    IsClosed {z : (Fin n → ℝ) × (Fin (n + 1) → ℝ) | greaterYInterlaces z.1 z.2} := by
  simp only [greaterYInterlaces, ofPred_forall, ofPred_and]
  apply isClosed_iInter
  intro i
  exact (isClosed_le ((continuous_apply i.castSucc).comp continuous_snd)
    ((continuous_apply i).comp continuous_fst)).inter
    (isClosed_le ((continuous_apply i).comp continuous_fst)
      ((continuous_apply i.succ).comp continuous_snd))

/-- Separating the weak reflection constraints from the physical state
domains allows the two levels to have different endpoint rules. -/
def interlacingLiveSet {nx ny : ℕ} (weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ)))
    (I J : Set ℝ) : Set ((Fin nx → ℝ) × (Fin ny → ℝ)) :=
  {z | z ∈ weak ∧ StrictMono z.2 ∧ (∀ i, z.1 i ∈ I) ∧ (∀ j, z.2 j ∈ J)}

theorem interlacingLiveSet_isLocallyClosed {nx ny : ℕ}
    {weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ))} (hw : IsClosed weak)
    {I J : Set ℝ} (hI : IsLocallyClosed I) (hJ : IsLocallyClosed J) :
    IsLocallyClosed (interlacingLiveSet weak I J) := by
  obtain ⟨UI, ZI, hUI, hZI, rfl⟩ := hI
  obtain ⟨UJ, ZJ, hUJ, hZJ, rfl⟩ := hJ
  let O : Set ((Fin nx → ℝ) × (Fin ny → ℝ)) :=
    {z | StrictMono z.2} ∩ (⋂ i, (fun z => z.1 i) ⁻¹' UI) ∩ (⋂ j, (fun z => z.2 j) ⁻¹' UJ)
  let C : Set ((Fin nx → ℝ) × (Fin ny → ℝ)) :=
    weak ∩ (⋂ i, (fun z => z.1 i) ⁻¹' ZI) ∩ (⋂ j, (fun z => z.2 j) ⁻¹' ZJ)
  refine ⟨O, C, ?_, ?_, ?_⟩
  · exact (((isOpen_liveStrictChamber ny).preimage continuous_snd).inter
      (isOpen_iInter_of_finite fun i => hUI.preimage ((continuous_apply i).comp continuous_fst))).inter
      (isOpen_iInter_of_finite fun j => hUJ.preimage ((continuous_apply j).comp continuous_snd))
  · exact (hw.inter (isClosed_iInter fun i => hZI.preimage ((continuous_apply i).comp continuous_fst))).inter
      (isClosed_iInter fun j => hZJ.preimage ((continuous_apply j).comp continuous_snd))
  · ext z
    simp only [interlacingLiveSet, O, C, mem_ofPred_eq, mem_inter_iff, mem_iInter,
      mem_preimage, forall_and]
    tauto

theorem interlacingLiveSet_measurableSet {nx ny : ℕ}
    {weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ))} (hw : IsClosed weak)
    {I J : Set ℝ} (hI : IsLocallyClosed I) (hJ : IsLocallyClosed J) :
    MeasurableSet (interlacingLiveSet weak I J) := by
  obtain ⟨U, Z, hU, hZ, h⟩ := interlacingLiveSet_isLocallyClosed hw hI hJ
  rw [h]
  exact hU.measurableSet.inter hZ.measurableSet

theorem interlacingLiveSet_locallyCompactSpace {nx ny : ℕ}
    {weak : Set ((Fin nx → ℝ) × (Fin ny → ℝ))} (hw : IsClosed weak)
    {I J : Set ℝ} (hI : IsLocallyClosed I) (hJ : IsLocallyClosed J) :
    LocallyCompactSpace (interlacingLiveSet weak I J) :=
  (interlacingLiveSet_isLocallyClosed hw hI hJ).locallyCompactSpace

end InterlacingDiffusions
