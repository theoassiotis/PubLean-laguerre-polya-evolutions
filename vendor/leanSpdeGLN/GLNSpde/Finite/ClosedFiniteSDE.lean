module

public import GLNSpde.Finite.ClosedPositiveSDE
public import GLNSpde.Finite.ZeroTailExtension

/-! Actual finite weak GL laws on the entire closed nonnegative chamber. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical

namespace GLNSpde
open Draft

variable {n : ℕ}

/-- The first zero coordinate, or the full rank if the row is positive. -/
def glPositiveRank (x : WPlus n) : ℕ :=
  Nat.find (show ∃ k : ℕ, ∀ i : Fin n, k ≤ i.val → x.val i = 0 from
    ⟨n, fun i hi => (Nat.not_le_of_lt i.isLt hi).elim⟩)

theorem glPositiveRank_le (x : WPlus n) : glPositiveRank x ≤ n :=
  Nat.find_min' _ (fun i hi => (Nat.not_le_of_lt i.isLt hi).elim)

theorem glPositiveRank_tail (x : WPlus n) (i : Fin n) (hi : glPositiveRank x ≤ i.val) :
    x.val i = 0 :=
  Nat.find_spec (H := show ∃ k : ℕ, ∀ i : Fin n, k ≤ i.val → x.val i = 0 from
    ⟨n, fun i hi => (Nat.not_le_of_lt i.isLt hi).elim⟩) i hi

theorem glPositiveRank_pos (x : WPlus n) (i : Fin n) (hi : i.val < glPositiveRank x) :
    0 < x.val i := by
  by_contra! h
  have hz : x.val i = 0 := le_antisymm h (x.property.2 i)
  have htail (j : Fin n) (hj : i.val ≤ j.val) : x.val j = 0 :=
    le_antisymm ((x.property.1 (show i ≤ j from hj)).trans_eq hz) (x.property.2 j)
  exact (Nat.not_le_of_lt hi) (Nat.find_min' _ htail)

def glPositivePrefix (x : WPlus n) : PositiveFiniteRow (glPositiveRank x) :=
  ⟨glPrefixRow (glPositiveRank_le x) x,
    fun i => glPositiveRank_pos x (Fin.castLE (glPositiveRank_le x) i) i.isLt⟩

@[simp] theorem glZeroExtend_positivePrefix (x : WPlus n) :
    glZeroExtendRow (glPositiveRank_le x) (glPositivePrefix x).val = x := by
  apply Subtype.ext
  funext i
  by_cases hi : i.val < glPositiveRank x
  · let j : Fin (glPositiveRank x) := ⟨i.val, hi⟩
    have he : Fin.castLE (glPositiveRank_le x) j = i := Fin.ext rfl
    rw [← he, glZeroExtendRow_prefix]
    change x.val (Fin.castLE (glPositiveRank_le x) j) = _
    rw [he]
  · rw [glZeroExtendRow_tail _ _ _ (Nat.le_of_not_gt hi), glPositiveRank_tail x i (Nat.le_of_not_gt hi)]

/-- Closed-start law built from the actual positive-entry law, preserving
the exact initial rank by absorbing the zero tail. -/
def closedGLFiniteLaw (θ : ℝ) (x : WPlus n) : PathLaw (WPlus n) :=
  glZeroExtendLaw (glPositiveRank_le x) (positiveFiniteEntryPathLaw θ (glPositivePrefix x))

theorem closedGLFiniteLaw_start (θ : ℝ) (x : WPlus n) :
    startsAt (closedGLFiniteLaw θ x) x := by
  simpa only [closedGLFiniteLaw, glZeroExtend_positivePrefix] using glZeroExtendLaw_start
    (glPositiveRank_le x) _ _ (positiveFiniteEntryPathLaw_start θ (glPositivePrefix x))

theorem closedGLFiniteLaw_solvesSDE (θ : ℝ) (x : WPlus n) :
    solvesSDE (closedGLFiniteLaw θ x)
      (fun y i => y.val i) (fun y i => y.val i) (fun y i => glFiniteDrift θ y.val i) :=
  glZeroExtendLaw_solvesSDE θ (glPositiveRank_le x) _
    (positiveFiniteEntryPathLaw_solvesSDE θ (glPositivePrefix x))

/-- Proposition 2.17 on the constructed law for every closed finite row. -/
theorem closedGLFinitePolynomialLaw_solvesSPDE (θ : ℝ) (x : WPlus n) :
    solvesSPDE Subtype.val (finiteGLPolynomialLaw (closedGLFiniteLaw θ x)) (glDrift θ) 1 :=
  finiteGLPolynomialLaw_solvesSPDE θ _ (closedGLFiniteLaw_solvesSDE θ x)

end GLNSpde
