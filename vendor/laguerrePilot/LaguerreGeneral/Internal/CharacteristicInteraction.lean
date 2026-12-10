module

public import LaguerreGeneral.Internal.CharacteristicPairSums
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
open Polynomial

namespace LaguerreGeneral.Internal

/-- The literal rational interaction on a finite characteristic product. -/
noncomputable def nodalInteraction {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (x : ι → ℝ) (m : ℕ) (z : ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s.erase i,
    x i ^ m / (x i - x j) * (-Polynomial.eval z (Lagrange.nodal (s.erase i) x))

lemma nodalInteraction_pair_one {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (x : ι → ℝ) (z : ℝ) (i j : ι)
    (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) (hgap : x i ≠ x j) :
    x i / (x i - x j) * (-Polynomial.eval z (Lagrange.nodal (s.erase i) x)) +
      x j / (x j - x i) * (-Polynomial.eval z (Lagrange.nodal (s.erase j) x)) =
        -z * Polynomial.eval z (Lagrange.nodal ((s.erase i).erase j) x) := by
  rw [eval_nodal_factor (s.erase i) x z j (Finset.mem_erase.mpr ⟨Ne.symm hij, hj⟩),
    eval_nodal_factor (s.erase j) x z i (Finset.mem_erase.mpr ⟨hij, hi⟩),
    show (s.erase j).erase i = (s.erase i).erase j from Finset.erase_right_comm]
  field_simp [sub_ne_zero.mpr hgap, sub_ne_zero.mpr (Ne.symm hgap)]
  ring

lemma nodalInteraction_pair_two {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (x : ι → ℝ) (z : ℝ) (i j : ι)
    (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) (hgap : x i ≠ x j) :
    x i ^ 2 / (x i - x j) * (-Polynomial.eval z (Lagrange.nodal (s.erase i) x)) +
      x j ^ 2 / (x j - x i) * (-Polynomial.eval z (Lagrange.nodal (s.erase j) x)) =
        (x i * x j - z * (x i + x j)) *
          Polynomial.eval z (Lagrange.nodal ((s.erase i).erase j) x) := by
  rw [eval_nodal_factor (s.erase i) x z j (Finset.mem_erase.mpr ⟨Ne.symm hij, hj⟩),
    eval_nodal_factor (s.erase j) x z i (Finset.mem_erase.mpr ⟨hij, hi⟩),
    show (s.erase j).erase i = (s.erase i).erase j from Finset.erase_right_comm]
  field_simp [sub_ne_zero.mpr hgap, sub_ne_zero.mpr (Ne.symm hgap)]
  ring

lemma nodalInteraction_one {ι : Type*} [LinearOrder ι]
    (s : Finset ι) (x : ι → ℝ) (hx : Set.InjOn x s) (z : ℝ) :
    nodalInteraction s x 1 z =
      -z * ∑ i ∈ s, ∑ j ∈ s.filter (fun j => i < j),
        Polynomial.eval z (Lagrange.nodal ((s.erase i).erase j) x) := by
  rw [nodalInteraction, sum_erase_finset_eq_lt_pair]
  simp only [pow_one, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  obtain ⟨hjs, hij⟩ := Finset.mem_filter.mp hj
  exact nodalInteraction_pair_one s x z i j hi hjs (ne_of_lt hij)
    (fun h => (ne_of_lt hij) (hx hi hjs h))

lemma nodalInteraction_two {ι : Type*} [LinearOrder ι]
    (s : Finset ι) (x : ι → ℝ) (hx : Set.InjOn x s) (z : ℝ) :
    nodalInteraction s x 2 z =
      ∑ i ∈ s, ∑ j ∈ s.filter (fun j => i < j),
        (x i * x j - z * (x i + x j)) *
          Polynomial.eval z (Lagrange.nodal ((s.erase i).erase j) x) := by
  rw [nodalInteraction, sum_erase_finset_eq_lt_pair]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  obtain ⟨hjs, hij⟩ := Finset.mem_filter.mp hj
  exact nodalInteraction_pair_two s x z i j hi hjs (ne_of_lt hij)
    (fun h => (ne_of_lt hij) (hx hi hjs h))

lemma two_mul_nodalInteraction_one {ι : Type*} [LinearOrder ι]
    (s : Finset ι) (x : ι → ℝ) (hx : Set.InjOn x s) (z : ℝ) :
    2 * nodalInteraction s x 1 z =
      -z * Polynomial.eval z (Lagrange.nodal s x).derivative.derivative := by
  rw [nodalInteraction_one s x hx, second_derivative_nodal_pairs]
  simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_finsetSum]
  ring

lemma two_mul_nodalInteraction_two {ι : Type*} [LinearOrder ι]
    (s : Finset ι) (x : ι → ℝ) (hx : Set.InjOn x s) (z : ℝ) :
    2 * nodalInteraction s x 2 z =
      (s.card : ℝ) * ((s.card : ℝ) - 1) * Polynomial.eval z (Lagrange.nodal s x) -
        z ^ 2 * Polynomial.eval z (Lagrange.nodal s x).derivative.derivative := by
  rw [nodalInteraction_two s x hx, two_mul_sum_lt_const,
    second_derivative_nodal_pairs]
  simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_finsetSum,
    Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  obtain ⟨hjs, hij⟩ := Finset.mem_filter.mp hj
  rw [eval_nodal_factor s x z i hi,
    eval_nodal_factor (s.erase i) x z j (Finset.mem_erase.mpr ⟨Ne.symm (ne_of_lt hij), hjs⟩)]
  ring

end LaguerreGeneral.Internal
