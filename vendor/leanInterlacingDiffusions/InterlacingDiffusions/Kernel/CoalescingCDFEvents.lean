module

public import InterlacingDiffusions.Kernel.CoalescingCDFCollision
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-! The actual ordered-threshold event has the same adjacent-coalescence
recursion as the Proposition2.5 determinant. Coalescing path construction and
its law are not asserted by these event identities. -/

@[expose] public section
open Set Filter MeasureTheory
namespace InterlacingDiffusions

/-- Adjacent coincident terminal coordinates make the later ordered threshold
redundant, so precisely the later coordinate/threshold is deleted. -/
theorem ordered_thresholds_adjacent_coalescence_iff {n : ℕ}
    (y v : Fin (n+1) → ℝ) (i : Fin n) (hcoalesced : y i.castSucc = y i.succ)
    (hv : v i.castSucc ≤ v i.succ) :
    (∀ k, y k ≤ v k) ↔ ∀ k : Fin n, y (i.succ.succAbove k) ≤ v (i.succ.succAbove k) := by
  constructor
  · intro h k
    exact h _
  · intro h k
    by_cases hk : k = i.succ
    · subst k
      have hh := h i
      rw [Fin.succAbove_succ_self] at hh
      exact hcoalesced ▸ hh.trans hv
    · obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq hk
      simpa only [hj] using h j

/-- The full actual terminal threshold event. Endpoint atoms are included by
its right-inclusive inequalities. -/
def coalescingThresholdEvent {Ω : Type*} {n : ℕ} (Y : Ω → Fin n → ℝ) (v : Fin n → ℝ) : Set Ω :=
  {ω | ∀ i, Y ω i ≤ v i}

theorem coalescingThresholdEvent_adjacent_recursion {Ω : Type*} {n : ℕ}
    (Y : Ω → Fin (n+1) → ℝ) (v : Fin (n+1) → ℝ) (i : Fin n)
    (hcoalesced : ∀ ω, Y ω i.castSucc = Y ω i.succ) (hv : v i.castSucc ≤ v i.succ) :
    coalescingThresholdEvent Y v = coalescingThresholdEvent
      (fun ω => Y ω ∘ i.succ.succAbove) (v ∘ i.succ.succAbove) := by
  ext ω
  exact ordered_thresholds_adjacent_coalescence_iff (Y ω) v i (hcoalesced ω) hv

/-- Actual AE coalescence gives equality of the two threshold probabilities;
no regularity or density of the full terminal law is needed. -/
theorem measure_coalescingThresholdEvent_adjacent_recursion {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {n : ℕ} (Y : Ω → Fin (n+1) → ℝ) (v : Fin (n+1) → ℝ) (i : Fin n)
    (hcoalesced : ∀ᵐ ω ∂P, Y ω i.castSucc = Y ω i.succ) (hv : v i.castSucc ≤ v i.succ) :
    P (coalescingThresholdEvent Y v) = P (coalescingThresholdEvent
      (fun ω => Y ω ∘ i.succ.succAbove) (v ∘ i.succ.succAbove)) := by
  apply measure_congr
  exact hcoalesced.mono fun ω hω =>
    propext (ordered_thresholds_adjacent_coalescence_iff (Y ω) v i hω hv)

end InterlacingDiffusions
