import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The sign of the triple interaction sum across a cut in §4.1. -/

open Finset

namespace ISDE

variable {N : ℕ}

/-- The third-index term in the cross-gap drift. At a repeated index the
term is zero, so unrestricted sums encode the off-diagonal sums. -/
noncomputable def crossGapTriple (x : Fin N → ℝ) (i j l : Fin N) : ℝ :=
  x j * x l / ((x i - x l) * (x j - x l))

private theorem crossGapTriple_upper_add_nonpos (x : Fin N → ℝ) (hx : StrictAnti x)
    {i j l : Fin N} (hij : i < j) (hlj : l < j) :
    crossGapTriple x i j l + crossGapTriple x l j i ≤ 0 := by
  by_cases hil : i = l
  · subst l
    simp [crossGapTriple]
  have hil' := sub_ne_zero.mpr (fun h => hil (hx.injective h))
  have hli' : x l - x i ≠ 0 := sub_ne_zero.mpr (fun h => hil (hx.injective h).symm)
  have hji : x j - x i < 0 := sub_neg.mpr (hx hij)
  have hjl : x j - x l < 0 := sub_neg.mpr (hx hlj)
  rw [show crossGapTriple x i j l + crossGapTriple x l j i =
      -(x j)^2 / ((x j - x l) * (x j - x i)) from by
    unfold crossGapTriple
    field_simp [hil',hli',hji.ne,hjl.ne]
    ring]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
    (mul_nonneg_of_nonpos_of_nonpos hjl.le hji.le)

private theorem crossGapTriple_lower_add_nonpos (x : Fin N → ℝ) (hx : StrictAnti x)
    (hpos : ∀ k, 0 ≤ x k) {i j l : Fin N} (hij : i < j) (hil : i < l) :
    crossGapTriple x i j l + crossGapTriple x i l j ≤ 0 := by
  by_cases hjl : j = l
  · subst l
    simp [crossGapTriple]
  have hjl' := sub_ne_zero.mpr (fun h => hjl (hx.injective h))
  have hlj' : x l - x j ≠ 0 := sub_ne_zero.mpr (fun h => hjl (hx.injective h).symm)
  have hij' := sub_pos.mpr (hx hij)
  have hil' := sub_pos.mpr (hx hil)
  rw [show crossGapTriple x i j l + crossGapTriple x i l j =
      -(x j * x l) / ((x i - x l) * (x i - x j)) from by
    unfold crossGapTriple
    field_simp [hjl',hlj',hij'.ne',hil'.ne']
    ring]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (hpos j) (hpos l)))
    (mul_nonneg hil'.le hij'.le)

/-- The sign follows by exchanging the two indices in the same group,
separately on each side of the cut. This is the sign calculation following
(118), with the third sum written over all indices. -/
theorem crossGapTriple_sum_nonpos (cut : Fin N) (x : Fin N → ℝ) (hx : StrictAnti x)
    (hpos : ∀ i, 0 ≤ x i) :
    (∑ i ∈ Iio cut, ∑ j ∈ Ici cut, ∑ l, crossGapTriple x i j l) ≤ 0 := by
  let U := Iio cut
  let L := Ici cut
  have hc {i j : Fin N} (hi : i ∈ U) (hj : j ∈ L) : i < j :=
    (mem_Iio.mp hi).trans_le (mem_Ici.mp hj)
  have hdisj : Disjoint U L := by
    apply disjoint_left.mpr
    intro i hi hj
    exact (mem_Iio.mp hi).not_ge (mem_Ici.mp hj)
  have hunion : U ∪ L = univ := by
    ext i
    simp only [U,L,mem_union,mem_Iio,mem_Ici,mem_univ,iff_true]
    exact lt_or_ge _ _
  have hs (i j : Fin N) : (∑ l, crossGapTriple x i j l) =
      (∑ l ∈ U, crossGapTriple x i j l) + ∑ l ∈ L, crossGapTriple x i j l := by
    rw [← sum_union hdisj,hunion]
  change (∑ i ∈ U, ∑ j ∈ L, ∑ l, crossGapTriple x i j l) ≤ 0
  simp_rw [hs,sum_add_distrib]
  apply add_nonpos
  · rw [sum_comm (s := U) (t := L)]
    apply sum_nonpos
    intro j hj
    have he : (∑ i ∈ U, ∑ l ∈ U, crossGapTriple x l j i) =
        ∑ i ∈ U, ∑ l ∈ U, crossGapTriple x i j l := sum_comm
    have h : (∑ i ∈ U, ∑ l ∈ U,
        (crossGapTriple x i j l + crossGapTriple x l j i)) ≤ 0 :=
      sum_nonpos fun i hi => sum_nonpos fun l hl =>
        crossGapTriple_upper_add_nonpos x hx (hc hi hj) (hc hl hj)
    simp_rw [sum_add_distrib] at h
    rw [he] at h
    linarith
  · apply sum_nonpos
    intro i hi
    have he : (∑ j ∈ L, ∑ l ∈ L, crossGapTriple x i l j) =
        ∑ j ∈ L, ∑ l ∈ L, crossGapTriple x i j l := sum_comm
    have h : (∑ j ∈ L, ∑ l ∈ L,
        (crossGapTriple x i j l + crossGapTriple x i l j)) ≤ 0 :=
      sum_nonpos fun j hj => sum_nonpos fun l hl =>
        crossGapTriple_lower_add_nonpos x hx hpos (hc hi hj) (hc hi hl)
    simp_rw [sum_add_distrib] at h
    rw [he] at h
    linarith

end ISDE
