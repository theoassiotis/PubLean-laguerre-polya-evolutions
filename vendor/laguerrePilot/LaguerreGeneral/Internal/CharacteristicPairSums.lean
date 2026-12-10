module

public import LaguerreGeneral.Internal.CharacteristicBezout
public import LaguerreGeneral.Internal.FinitePairSums
import Mathlib.Tactic

public section

open scoped BigOperators
open Polynomial

namespace LaguerreGeneral.Internal

lemma sum_erase_finset_eq_lt_pair {ι R : Type*} [LinearOrder ι] [AddCommMonoid R]
    (s : Finset ι) (F : ι → ι → R) :
    (∑ i ∈ s, ∑ j ∈ s.erase i, F i j) =
      ∑ i ∈ s, ∑ j ∈ s.filter (fun j => i < j), (F i j + F j i) := by
  have hrow (i : ι) : (∑ j ∈ s.erase i, F i j) =
      (∑ j ∈ s, if i < j then F i j else 0) +
        ∑ j ∈ s, if j < i then F i j else 0 := by
    calc
      _ = ∑ j ∈ s.erase i,
          ((if i < j then F i j else 0) + (if j < i then F i j else 0)) := by
        apply Finset.sum_congr rfl
        intro j hj
        rcases lt_or_gt_of_ne (Finset.mem_erase.mp hj).1 with h | h
        · simp only [h, not_lt_of_gt h, ite_true, ite_false, zero_add]
        · simp only [h, not_lt_of_gt h, ite_true, ite_false, add_zero]
      _ = ∑ j ∈ s, ((if i < j then F i j else 0) + (if j < i then F i j else 0)) :=
        Finset.sum_erase s (by simp only [lt_self_iff_false, ite_false, add_zero])
      _ = _ := Finset.sum_add_distrib
  have hswap : (∑ i ∈ s, ∑ j ∈ s, if j < i then F i j else 0) =
      ∑ i ∈ s, ∑ j ∈ s, if i < j then F j i else 0 := Finset.sum_comm
  simp_rw [hrow]
  rw [Finset.sum_add_distrib, hswap, ← Finset.sum_add_distrib]
  simp_rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i < j <;> simp only [h, ite_true, ite_false, add_zero]

lemma cast_card_erase_of_mem {ι R : Type*} [DecidableEq ι] [CommRing R]
    (s : Finset ι) (i : ι) (hi : i ∈ s) : ((s.erase i).card : R) = (s.card : R) - 1 := by
  have h := congrArg (fun k : ℕ => (k : R)) (Finset.card_erase_add_one hi)
  simp only [Nat.cast_add, Nat.cast_one] at h
  exact eq_sub_iff_add_eq.mpr h

lemma second_derivative_nodal_pairs {ι R : Type*} [LinearOrder ι] [CommRing R]
    (s : Finset ι) (x : ι → R) :
    (Lagrange.nodal s x).derivative.derivative =
      2 * ∑ i ∈ s, ∑ j ∈ s.filter (fun j => i < j), Lagrange.nodal ((s.erase i).erase j) x := by
  simp only [Lagrange.derivative_nodal, Polynomial.derivative_sum]
  rw [sum_erase_finset_eq_lt_pair]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.erase_right_comm]
  ring

lemma two_mul_sum_lt_const {ι R : Type*} [LinearOrder ι] [CommRing R]
    (s : Finset ι) (c : R) :
    (s.card : R) * ((s.card : R) - 1) * c =
      2 * ∑ i ∈ s, ∑ _j ∈ s.filter (fun j => i < j), c := by
  have hrows : (∑ i ∈ s, ∑ _j ∈ s.erase i, c) = (s.card : R) * ((s.card : R) - 1) * c := by
    calc
      _ = ∑ _i ∈ s, ((s.card : R) - 1) * c := by
        apply Finset.sum_congr rfl
        intro i hi
        simp only [Finset.sum_const, nsmul_eq_mul, cast_card_erase_of_mem s i hi]
      _ = _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring
  rw [sum_erase_finset_eq_lt_pair] at hrows
  calc
    _ = ∑ i ∈ s, ∑ _j ∈ s.filter (fun j => i < j), (c + c) := hrows.symm
    _ = _ := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

end LaguerreGeneral.Internal
