module

public import LaguerreGeneral.Internal.CharacteristicBezoutBilinear
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
open Polynomial

namespace LaguerreGeneral.Internal

/-- The literal weight-linear characteristic polynomial for a deleted-root link. -/
noncomputable def weightedNodalPolynomial {R : Type*} [CommRing R]
    (N : ℕ) (x w : Fin N → R) : Polynomial R :=
  ∑ j : Fin N, Polynomial.C (w j) * Lagrange.nodal (Finset.univ.erase j) x

/-- The unsigned deleted-root factor of an upper derivative; the diagonal is zero.
The actual node derivative has a minus sign, which cancels in its two-factor Gram product. -/
noncomputable def nodalGradientEntry {R : Type*} [CommRing R]
    (N : ℕ) (x : Fin N → R) (i j : Fin N) (z : R) : R :=
  if i = j then 0 else Polynomial.eval z (Lagrange.nodal ((Finset.univ.erase i).erase j) x)

noncomputable def weightedNodalGradientValue {R : Type*} [CommRing R]
    (N : ℕ) (x w : Fin N → R) (i : Fin N) (z : R) : R :=
  ∑ j : Fin N, w j * nodalGradientEntry N x i j z

noncomputable def mixedNodalCovariance {R : Type*} [CommRing R]
    (N : ℕ) (x : Fin N → R) (m : ℕ) (j k : Fin N) (z t : R) : R :=
  ∑ i : Fin N, x i ^ m * nodalGradientEntry N x i j z * nodalGradientEntry N x i k t

noncomputable def weightedNodalCovariance {R : Type*} [CommRing R]
    (N : ℕ) (x w : Fin N → R) (m : ℕ) (z t : R) : R :=
  ∑ i : Fin N, x i ^ m * weightedNodalGradientValue N x w i z * weightedNodalGradientValue N x w i t

lemma nodalGradientEntry_symm {R : Type*} [CommRing R]
    (N : ℕ) (x : Fin N → R) (i j : Fin N) (z : R) :
    nodalGradientEntry N x i j z = nodalGradientEntry N x j i z := by
  by_cases h : i = j
  · subst j
    rfl
  · simp only [nodalGradientEntry, h, Ne.symm h, ite_false, Finset.erase_right_comm]

lemma mixedNodalCovariance_diagonal {R : Type*} [CommRing R]
    (N : ℕ) (x : Fin N → R) (m : ℕ) (j : Fin N) (z t : R) :
    mixedNodalCovariance N x m j j z t = nodalCovariance (Finset.univ.erase j) x m z t := by
  unfold mixedNodalCovariance
  have hz : x j ^ m * nodalGradientEntry N x j j z * nodalGradientEntry N x j j t = 0 := by
    simp only [nodalGradientEntry, ite_true, mul_zero]
  calc
    _ = ∑ i ∈ Finset.univ.erase j,
        x i ^ m * nodalGradientEntry N x i j z * nodalGradientEntry N x i j t :=
      (Finset.sum_erase (Finset.univ : Finset (Fin N)) (a := j)
        (f := fun i => x i ^ m * nodalGradientEntry N x i j z * nodalGradientEntry N x i j t) hz).symm
    _ = _ := by
      unfold nodalCovariance
      apply Finset.sum_congr rfl
      intro i hi
      have hij := (Finset.mem_erase.mp hi).1
      simp only [nodalGradientEntry, hij, ite_false, Finset.erase_right_comm]

lemma weightedNodalCovariance_expansion {R : Type*} [CommRing R]
    (N : ℕ) (x w : Fin N → R) (m : ℕ) (z t : R) :
    weightedNodalCovariance N x w m z t =
      ∑ j : Fin N, ∑ k : Fin N, w j * w k * mixedNodalCovariance N x m j k z t := by
  simp only [weightedNodalCovariance, weightedNodalGradientValue, mixedNodalCovariance,
    Finset.sum_mul, Finset.mul_sum]
  have hswap (F : Fin N → Fin N → Fin N → R) :
      (∑ i : Fin N, ∑ k : Fin N, ∑ j : Fin N, F i k j) =
        ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, F i k j := by
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_comm
  rw [hswap, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma firstBezoutBilinear_weighted_expansion {R : Type*} [CommRing R]
    (N : ℕ) (x w : Fin N → R) (z t : R) :
    firstBezoutBilinear (weightedNodalPolynomial N x w) (weightedNodalPolynomial N x w) z t =
      ∑ j : Fin N, ∑ k : Fin N, w j * w k *
        firstBezoutBilinear (Lagrange.nodal (Finset.univ.erase k) x)
          (Lagrange.nodal (Finset.univ.erase j) x) z t := by
  conv_lhs =>
    unfold firstBezoutBilinear
    simp only [weightedNodalPolynomial, Polynomial.derivative_sum, Polynomial.derivative_C_mul,
      Polynomial.eval_finsetSum, Polynomial.eval_C_mul, Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  unfold firstBezoutBilinear
  ring

lemma secondBezoutBilinear_weighted_expansion {R : Type*} [CommRing R]
    (N : ℕ) (c : R) (x w : Fin N → R) (z t : R) :
    secondBezoutBilinear c (weightedNodalPolynomial N x w) (weightedNodalPolynomial N x w) z t =
      ∑ j : Fin N, ∑ k : Fin N, w j * w k *
        secondBezoutBilinear c (Lagrange.nodal (Finset.univ.erase k) x)
          (Lagrange.nodal (Finset.univ.erase j) x) z t := by
  conv_lhs =>
    unfold secondBezoutBilinear
    simp only [weightedNodalPolynomial, Polynomial.derivative_sum, Polynomial.derivative_C_mul,
      Polynomial.eval_finsetSum, Polynomial.eval_C_mul, Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  unfold secondBezoutBilinear
  ring

lemma weightedNodalCovariance_diagonal_pairs {R : Type*} [CommRing R]
    (N : ℕ) (x w : Fin N → R) (m : ℕ) (z t : R) :
    weightedNodalCovariance N x w m z t =
      (∑ j : Fin N, w j * w j * mixedNodalCovariance N x m j j z t) +
        ∑ j : Fin N, ∑ k ∈ Finset.univ.filter (fun k => j < k),
          w j * w k * (mixedNodalCovariance N x m j k z t + mixedNodalCovariance N x m k j z t) := by
  rw [weightedNodalCovariance_expansion, sum_sum_eq_diagonal_add_lt_pair]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma firstBezoutBilinear_weighted_diagonal_pairs {R : Type*} [CommRing R]
    (N : ℕ) (x w : Fin N → R) (z t : R) :
    firstBezoutBilinear (weightedNodalPolynomial N x w) (weightedNodalPolynomial N x w) z t =
      (∑ j : Fin N, w j * w j * firstBezoutBilinear (Lagrange.nodal (Finset.univ.erase j) x)
        (Lagrange.nodal (Finset.univ.erase j) x) z t) +
        ∑ j : Fin N, ∑ k ∈ Finset.univ.filter (fun k => j < k), w j * w k *
          (firstBezoutBilinear (Lagrange.nodal (Finset.univ.erase j) x)
              (Lagrange.nodal (Finset.univ.erase k) x) z t +
            firstBezoutBilinear (Lagrange.nodal (Finset.univ.erase k) x)
              (Lagrange.nodal (Finset.univ.erase j) x) z t) := by
  rw [firstBezoutBilinear_weighted_expansion, sum_sum_eq_diagonal_add_lt_pair]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma secondBezoutBilinear_weighted_diagonal_pairs {R : Type*} [CommRing R]
    (N : ℕ) (c : R) (x w : Fin N → R) (z t : R) :
    secondBezoutBilinear c (weightedNodalPolynomial N x w) (weightedNodalPolynomial N x w) z t =
      (∑ j : Fin N, w j * w j * secondBezoutBilinear c (Lagrange.nodal (Finset.univ.erase j) x)
        (Lagrange.nodal (Finset.univ.erase j) x) z t) +
        ∑ j : Fin N, ∑ k ∈ Finset.univ.filter (fun k => j < k), w j * w k *
          (secondBezoutBilinear c (Lagrange.nodal (Finset.univ.erase j) x)
              (Lagrange.nodal (Finset.univ.erase k) x) z t +
            secondBezoutBilinear c (Lagrange.nodal (Finset.univ.erase k) x)
              (Lagrange.nodal (Finset.univ.erase j) x) z t) := by
  rw [secondBezoutBilinear_weighted_expansion, sum_sum_eq_diagonal_add_lt_pair]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

end LaguerreGeneral.Internal
