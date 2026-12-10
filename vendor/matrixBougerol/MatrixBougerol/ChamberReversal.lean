module

public import Mathlib.Data.Fin.Rev
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Monotone.Basic

/-!
# Reversing the Weyl chamber convention

The paper orders coordinates increasingly, while the OV library reports
decreasing coordinates. Reversal preserves independent-coordinate Lebesgue
volume; weak order includes collisions. This file does not import OV yet.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace MatrixBougerol

/-- Coordinate reversal, including the empty tuple. -/
def reverseCoordinates {N : ℕ} (x : Fin N → ℝ) (i : Fin N) : ℝ := x i.rev

theorem reverseCoordinates_involutive (N : ℕ) :
    Function.Involutive (@reverseCoordinates N) := by
  intro x
  funext i
  exact congrArg x (Fin.rev_rev i)

theorem monotone_reverseCoordinates_iff {N : ℕ} (x : Fin N → ℝ) :
    Monotone (reverseCoordinates x) ↔ Antitone x := by
  constructor
  · intro h i j hij
    simpa only [reverseCoordinates, Fin.rev_rev] using h (Fin.rev_le_rev.mpr hij)
  · intro h i j hij
    exact h (Fin.rev_le_rev.mpr hij)

theorem antitone_reverseCoordinates_iff {N : ℕ} (x : Fin N → ℝ) :
    Antitone (reverseCoordinates x) ↔ Monotone x := by
  constructor
  · intro h i j hij
    simpa only [reverseCoordinates, Fin.rev_rev] using h (Fin.rev_le_rev.mpr hij)
  · intro h i j hij
    exact h (Fin.rev_le_rev.mpr hij)

/-- No determinant or off-diagonal factor is introduced by reversing real
eigenvalue coordinates. -/
theorem measurePreserving_reverseCoordinates (N : ℕ) :
    MeasurePreserving (@reverseCoordinates N) volume volume := by
  have h := volume_measurePreserving_piCongrLeft (fun _ : Fin N => ℝ) Fin.revPerm
  convert h using 1
  funext x i
  simpa only [reverseCoordinates, Fin.revPerm_apply, Fin.rev_rev] using
    (MeasurableEquiv.piCongrLeft_apply_apply Fin.revPerm (β := fun _ : Fin N => ℝ) x i.rev).symm

theorem prod_reverseCoordinates {N : ℕ} (w : ℝ → ℝ) (x : Fin N → ℝ) :
    ∏ i, w (reverseCoordinates x i) = ∏ i, w (x i) := by
  exact Fin.rev_bijective.prod_comp (fun i => w (x i))

end MatrixBougerol
