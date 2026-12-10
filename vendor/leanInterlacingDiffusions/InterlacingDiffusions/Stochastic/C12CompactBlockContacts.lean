module

public import InterlacingDiffusions.Stochastic.C12CompactJoinedPrefix

/-! Actual moving-Y contact geometry for compact source constructors. Exterior
artificial construction walls are used only under a proved strict avoidance
hypothesis. No Neumann condition is invented at those artificial endpoints. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal

namespace InterlacingDiffusions.Stochastic

variable {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Unequal source contacts are actual Y contacts when the artificial exterior
endpoints are strictly avoided and the supplied Y representatives agree with
the actual scalar paths on the common prefix. -/
lemma unequal_actual_contact_geometry (d : CompactUnequalInput n Ω)
    (X : Fin (n+1) → ℝ≥0 → Ω → ℝ) (Y : Fin n → ℝ≥0 → Ω → ℝ) (κ : Ω → ℝ≥0)
    (hmatch : ∀ j, ∀ᵐ ω ∂P, ∀ s ≤ κ ω, d.Y j ω s = Y j s ω)
    (hinside : ∀ᵐ ω ∂P, ∀ s ≤ κ ω, ∀ i, d.a < X i s ω ∧ X i s ω < d.c) :
    (∀ᵐ ω ∂P, ∀ s ≤ κ ω, ∀ i, X i s ω = d.lower i ω s → ∃ j, X i s ω = Y j s ω) ∧
    (∀ᵐ ω ∂P, ∀ s ≤ κ ω, ∀ i, X i s ω = d.upper i ω s → ∃ j, X i s ω = Y j s ω) := by
  have hm := ae_all_iff.mpr hmatch
  constructor
  · filter_upwards [hm,hinside] with ω hy hx s hs i hi
    revert hi
    refine Fin.cases ?_ (fun j => ?_) i
    · intro hi
      have hh : X 0 s ω = d.a := by simpa only [CompactUnequalInput.lower,Fin.cons_zero,ContinuousMap.const_apply] using hi
      exact ((ne_of_gt (hx s hs 0).1) hh).elim
    · intro hi
      refine ⟨j,hi.trans ?_⟩
      simpa only [CompactUnequalInput.lower,Fin.cons_succ] using hy j s hs
  · filter_upwards [hm,hinside] with ω hy hx s hs i hi
    revert hi
    refine Fin.lastCases ?_ (fun j => ?_) i
    · intro hi
      have hh : X (Fin.last n) s ω = d.c := by
        simpa only [CompactUnequalInput.upper,Fin.snoc_last,ContinuousMap.const_apply] using hi
      exact ((ne_of_lt (hx s hs (Fin.last n)).2) hh).elim
    · intro hi
      refine ⟨j,hi.trans ?_⟩
      simpa only [CompactUnequalInput.upper,Fin.snoc_castSucc] using hy j s hs

/-- Equal-size source contacts are actual Y contacts once the sole artificial
right exterior construction wall is strictly avoided. There is no artificial
left exterior X wall in this orientation. -/
lemma equal_actual_contact_geometry (d : CompactEqualInput n Ω)
    (X Y : Fin (n+1) → ℝ≥0 → Ω → ℝ) (κ : Ω → ℝ≥0)
    (hmatch : ∀ j, ∀ᵐ ω ∂P, ∀ s ≤ κ ω, d.Y j ω s = Y j s ω)
    (hupper : ∀ᵐ ω ∂P, ∀ s ≤ κ ω, ∀ i, X i s ω < d.c) :
    (∀ᵐ ω ∂P, ∀ s ≤ κ ω, ∀ i, X i s ω = d.Y i ω s → ∃ j, X i s ω = Y j s ω) ∧
    (∀ᵐ ω ∂P, ∀ s ≤ κ ω, ∀ i, X i s ω = d.upper i ω s → ∃ j, X i s ω = Y j s ω) := by
  have hm := ae_all_iff.mpr hmatch
  constructor
  · filter_upwards [hm] with ω hy s hs i hi
    exact ⟨i,hi.trans (hy i s hs)⟩
  · filter_upwards [hm,hupper] with ω hy hx s hs i hi
    revert hi
    refine Fin.lastCases ?_ (fun j => ?_) i
    · intro hi
      have hh : X (Fin.last n) s ω = d.c := by
        simpa only [CompactEqualInput.upper,Fin.snoc_last,ContinuousMap.const_apply] using hi
      exact ((ne_of_lt (hx s hs (Fin.last n))) hh).elim
    · intro hi
      refine ⟨j.succ,hi.trans ?_⟩
      simpa only [CompactEqualInput.upper,Fin.snoc_castSucc] using hy j.succ s hs

end InterlacingDiffusions.Stochastic
