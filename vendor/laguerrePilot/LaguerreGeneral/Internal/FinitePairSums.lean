module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

public section

open scoped BigOperators

namespace LaguerreGeneral.Internal

/-- Ordered off-diagonal sums regroup into unordered pairs over any additive commutative monoid. -/
lemma sum_erase_eq_sum_lt_pair_generic (n : ℕ) {R : Type*} [AddCommMonoid R]
    (F : Fin n → Fin n → R) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, F i j) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), (F i j + F j i) := by
  have hrow (i : Fin n) : (∑ j ∈ Finset.univ.erase i, F i j) =
      (∑ j : Fin n, if i < j then F i j else 0) +
        ∑ j : Fin n, if j < i then F i j else 0 := by
    calc
      _ = ∑ j ∈ Finset.univ.erase i,
          ((if i < j then F i j else 0) + (if j < i then F i j else 0)) := by
        apply Finset.sum_congr rfl
        intro j hj
        rcases lt_or_gt_of_ne (Finset.mem_erase.mp hj).1 with h | h
        · simp only [h, not_lt_of_gt h, ite_true, ite_false, zero_add]
        · simp only [h, not_lt_of_gt h, ite_true, ite_false, add_zero]
      _ = ∑ j : Fin n, ((if i < j then F i j else 0) + (if j < i then F i j else 0)) :=
        Finset.sum_erase Finset.univ (by simp only [lt_self_iff_false, ite_false, add_zero])
      _ = _ := Finset.sum_add_distrib
  have hswap : (∑ i : Fin n, ∑ j : Fin n, if j < i then F i j else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then F j i else 0 := Finset.sum_comm
  simp_rw [hrow]
  rw [Finset.sum_add_distrib, hswap, ← Finset.sum_add_distrib]
  simp_rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i < j <;> simp only [h, ite_true, ite_false, add_zero]

/-- A full double sum is its diagonal plus the symmetric unordered-pair sum. -/
lemma sum_sum_eq_diagonal_add_lt_pair (n : ℕ) {R : Type*} [AddCommMonoid R]
    (F : Fin n → Fin n → R) :
    (∑ i : Fin n, ∑ j : Fin n, F i j) =
      (∑ i : Fin n, F i i) +
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), (F i j + F j i) := by
  have hrow (i : Fin n) : (∑ j : Fin n, F i j) =
      F i i + ∑ j ∈ Finset.univ.erase i, F i j :=
    (Finset.add_sum_erase Finset.univ (F i) (Finset.mem_univ i)).symm
  simp_rw [hrow]
  rw [Finset.sum_add_distrib, sum_erase_eq_sum_lt_pair_generic]

end LaguerreGeneral.Internal
