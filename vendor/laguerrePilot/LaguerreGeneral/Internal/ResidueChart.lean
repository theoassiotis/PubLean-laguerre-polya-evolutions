module

public import LaguerreGeneral.Internal.ResiduePolynomial
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
open Polynomial Finset Set

namespace LaguerreGeneral.Internal

/-- Interior of the source interlacing box. -/
def strictInterlacingSet (n : ℕ) (x : Fin (n + 1) → ℝ) : Set (Fin n → ℝ) :=
  {y | ∀ i, x i.castSucc < y i ∧ y i < x i.succ}

/-- Coordinate chart of the positive simplex, with the last weight determined by the sum. -/
def openWeightSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {u | (∀ i, 0 < u i) ∧ (∑ i, u i) < 1}

noncomputable def residueChart (n : ℕ) (x : Fin (n + 1) → ℝ)
    (y : Fin n → ℝ) : Fin n → ℝ :=
  fun i => residueWeightExpr n x y i.castSucc

lemma residueChart_mapsTo (n : ℕ) (x : Fin (n + 1) → ℝ) (hx : StrictMono x) :
    Set.MapsTo (residueChart n x) (strictInterlacingSet n x) (openWeightSimplex n) := by
  intro y hy
  constructor
  · intro i
    exact residueWeightExpr_pos n x hx y hy i.castSucc
  · have hsum := residueWeightExpr_sum n x hx y
    rw [Fin.sum_univ_castSucc] at hsum
    have hlast := residueWeightExpr_pos n x hx y hy (Fin.last n)
    change (∑ i : Fin n, residueWeightExpr n x y i.castSucc) < 1
    linarith only [hsum, hlast]

lemma residueChart_injOn (n : ℕ) (x : Fin (n + 1) → ℝ) (hx : StrictMono x) :
    Set.InjOn (residueChart n x) (strictInterlacingSet n x) := by
  intro y hy z hz hchart
  apply residueWeightExpr_injective n x hx y z hy hz
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · have hsy := residueWeightExpr_sum n x hx y
    have hsz := residueWeightExpr_sum n x hx z
    rw [Fin.sum_univ_castSucc] at hsy hsz
    have hc : (∑ i : Fin n, residueWeightExpr n x y i.castSucc) =
        ∑ i : Fin n, residueWeightExpr n x z i.castSucc := by
      exact congrArg (fun u : Fin n → ℝ => ∑ i, u i) hchart
    linarith only [hsy, hsz, hc]
  · exact congrFun hchart i

lemma residueChart_surjOn (n : ℕ) (x : Fin (n + 1) → ℝ) (hx : StrictMono x) :
    Set.SurjOn (residueChart n x) (strictInterlacingSet n x) (openWeightSimplex n) := by
  intro u hu
  let w : Fin (n + 1) → ℝ := Fin.snoc u (1 - ∑ i, u i)
  have hw : ∀ j, 0 < w j := by
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa only [w, Fin.snoc_last] using sub_pos.mpr hu.2
    · simpa only [w, Fin.snoc_castSucc] using hu.1 i
  have hsum : ∑ j : Fin (n + 1), w j = 1 := by
    rw [Fin.sum_univ_castSucc]
    simp only [w, Fin.snoc_last, Fin.snoc_castSucc]
    ring
  obtain ⟨y, hy, _⟩ := residueWeightExpr_existsUnique n x hx w hw hsum
  refine ⟨y, hy.1, ?_⟩
  funext i
  change residueWeightExpr n x y i.castSucc = u i
  rw [congrFun hy.2 i.castSucc]
  simp only [w, Fin.snoc_castSucc]

/-- The actual polynomial residue map is a bijection of open n-dimensional domains. -/
lemma residueChart_bijOn (n : ℕ) (x : Fin (n + 1) → ℝ) (hx : StrictMono x) :
    Set.BijOn (residueChart n x) (strictInterlacingSet n x) (openWeightSimplex n) :=
  ⟨residueChart_mapsTo n x hx, residueChart_injOn n x hx, residueChart_surjOn n x hx⟩

lemma continuous_residueChart (n : ℕ) (x : Fin (n + 1) → ℝ) :
    Continuous (residueChart n x) := by
  apply continuous_pi
  intro i
  exact continuous_residueWeightExpr n x i.castSucc

end LaguerreGeneral.Internal
