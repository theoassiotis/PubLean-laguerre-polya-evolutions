module

public import LaguerreGeneral.Internal.CollisionCancellation
import Mathlib.Tactic

public section

open scoped BigOperators
open MvPolynomial

namespace LaguerreGeneral.Internal

/-- Regroup the ordered off-diagonal sum into unordered pairs. -/
lemma sum_erase_eq_sum_lt_pair (n : ℕ) (F : Fin n → Fin n → ℝ) :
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

/-- The literal ordered rational interaction equals the paired quotient sum.
The identity itself uses totalized real division and holds even on collisions. -/
lemma interaction_sum_eq_paired (n m : ℕ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    (∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, (x i) ^ m / (x i - x j)) * partialExpr n i f x) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        ((x i) ^ m * partialExpr n i f x - (x j) ^ m * partialExpr n j f x) / (x i - x j) := by
  simp_rw [Finset.sum_mul]
  rw [sum_erase_eq_sum_lt_pair]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [show x j - x i = -(x i - x j) by ring, div_neg]
  ring

/-- Every power-weighted paired interaction of a symmetric polynomial has a
polynomial representative at every tuple of distinct coordinates. -/
lemma exists_interaction_polynomial (n m : ℕ) (p : MvPolynomial (Fin n) ℝ) (hp : p.IsSymmetric) :
    ∃ Q : MvPolynomial (Fin n) ℝ, ∀ x : Fin n → ℝ, Function.Injective x →
      (∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, (x i) ^ m / (x i - x j)) *
        partialExpr n i (fun y => MvPolynomial.eval y p) x) = MvPolynomial.eval x Q := by
  choose q _ hq using fun i j => exists_pair_interaction_polynomial n m p hp i j
  refine ⟨∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), q i j, ?_⟩
  intro x hx
  rw [interaction_sum_eq_paired]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j hj
  exact hq i j x (hx.ne (Finset.mem_filter.mp hj).2.ne)

end LaguerreGeneral.Internal
