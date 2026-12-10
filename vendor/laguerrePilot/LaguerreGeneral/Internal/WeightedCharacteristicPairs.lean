module

public import LaguerreGeneral.Internal.WeightedCharacteristic
import Mathlib.Tactic

public section

open scoped BigOperators
open Polynomial

namespace LaguerreGeneral.Internal

lemma nodal_erase_left_factor {R : Type*} [CommRing R]
    (N : ℕ) (x : Fin N → R) (j k : Fin N) (hjk : j ≠ k) :
    Lagrange.nodal (Finset.univ.erase j) x =
      (Polynomial.X - Polynomial.C (x k)) * Lagrange.nodal ((Finset.univ.erase j).erase k) x :=
  Lagrange.nodal_eq_mul_nodal_erase (Finset.mem_erase.mpr ⟨Ne.symm hjk, Finset.mem_univ k⟩)

lemma nodal_erase_right_factor {R : Type*} [CommRing R]
    (N : ℕ) (x : Fin N → R) (j k : Fin N) (hjk : j ≠ k) :
    Lagrange.nodal (Finset.univ.erase k) x =
      (Polynomial.X - Polynomial.C (x j)) * Lagrange.nodal ((Finset.univ.erase j).erase k) x := by
  rw [nodal_erase_left_factor N x k j (Ne.symm hjk), Finset.erase_right_comm]

lemma mixedNodalCovariance_offDiagonal {R : Type*} [CommRing R]
    (N : ℕ) (x : Fin N → R) (m : ℕ) (j k : Fin N) (hjk : j ≠ k) (z t : R) :
    mixedNodalCovariance N x m j k z t =
      (z - x k) * (t - x j) * nodalCovariance ((Finset.univ.erase j).erase k) x m z t := by
  let F : Fin N → R := fun i => x i ^ m * nodalGradientEntry N x i j z * nodalGradientEntry N x i k t
  have hzj : F j = 0 := by simp only [F, nodalGradientEntry, ite_true, mul_zero, zero_mul]
  have hzk : F k = 0 := by simp only [F, nodalGradientEntry, ite_true, mul_zero]
  change (∑ i : Fin N, F i) = _
  calc
    _ = ∑ i ∈ Finset.univ.erase j, F i :=
      (Finset.sum_erase (Finset.univ : Finset (Fin N)) (a := j) (f := F) hzj).symm
    _ = ∑ i ∈ (Finset.univ.erase j).erase k, F i :=
      (Finset.sum_erase (Finset.univ.erase j) (a := k) (f := F) hzk).symm
    _ = _ := by
      unfold nodalCovariance
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hik : i ≠ k := (Finset.mem_erase.mp hi).1
      have hij : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hkmem : k ∈ (Finset.univ.erase i).erase j :=
        Finset.mem_erase.mpr ⟨Ne.symm hjk, Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ k⟩⟩
      have hjmem : j ∈ (Finset.univ.erase i).erase k :=
        Finset.mem_erase.mpr ⟨hjk, Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩⟩
      simp only [F, nodalGradientEntry, hij, hik, ite_false]
      rw [eval_nodal_factor _ x z k hkmem, eval_nodal_factor _ x t j hjmem]
      simp only [Finset.erase_right_comm]
      ring

lemma cast_card_erase_univ {R : Type*} [CommRing R] (N : ℕ) (j : Fin N) :
    (((Finset.univ : Finset (Fin N)).erase j).card : R) = (N : R) - 1 := by
  have h := congrArg (fun k : ℕ => (k : R)) (Finset.card_erase_add_one (Finset.mem_univ j))
  simp only [Nat.cast_add, Nat.cast_one, Finset.card_univ, Fintype.card_fin] at h
  exact eq_sub_iff_add_eq.mpr h

lemma cast_card_erase_erase_univ {R : Type*} [CommRing R] (N : ℕ) (j k : Fin N) (hjk : j ≠ k) :
    ((((Finset.univ : Finset (Fin N)).erase j).erase k).card : R) = (N : R) - 2 := by
  have hmem : k ∈ (Finset.univ : Finset (Fin N)).erase j :=
    Finset.mem_erase.mpr ⟨Ne.symm hjk, Finset.mem_univ k⟩
  have h := congrArg (fun a : ℕ => (a : R)) (Finset.card_erase_add_one hmem)
  simp only [Nat.cast_add, Nat.cast_one] at h
  rw [cast_card_erase_univ] at h
  calc
    _ = (N : R) - 1 - 1 := eq_sub_iff_add_eq.mpr h
    _ = _ := by ring

lemma firstBezoutBilinear_erase_pair {R : Type*} [CommRing R]
    (N : ℕ) (x : Fin N → R) (j k : Fin N) (hjk : j ≠ k) (z t : R) :
    firstBezoutBilinear (Lagrange.nodal (Finset.univ.erase j) x)
        (Lagrange.nodal (Finset.univ.erase k) x) z t +
      firstBezoutBilinear (Lagrange.nodal (Finset.univ.erase k) x)
        (Lagrange.nodal (Finset.univ.erase j) x) z t =
      (z - t) * (((z - x k) * (t - x j) + (z - x j) * (t - x k)) *
        nodalCovariance ((Finset.univ.erase j).erase k) x 1 z t +
          (x j + x k) * Polynomial.eval z (Lagrange.nodal ((Finset.univ.erase j).erase k) x) *
            Polynomial.eval t (Lagrange.nodal ((Finset.univ.erase j).erase k) x)) := by
  rw [nodal_erase_left_factor N x j k hjk, nodal_erase_right_factor N x j k hjk,
    firstBezoutBilinear_linear_factors, firstBezoutBilinear_nodal]
  ring

lemma secondBezoutBilinear_erase_pair {R : Type*} [CommRing R]
    (N : ℕ) (x : Fin N → R) (j k : Fin N) (hjk : j ≠ k) (z t : R) :
    secondBezoutBilinear ((N : R) - 1) (Lagrange.nodal (Finset.univ.erase j) x)
        (Lagrange.nodal (Finset.univ.erase k) x) z t +
      secondBezoutBilinear ((N : R) - 1) (Lagrange.nodal (Finset.univ.erase k) x)
        (Lagrange.nodal (Finset.univ.erase j) x) z t =
      (z - t) * (((z - x k) * (t - x j) + (z - x j) * (t - x k)) *
        nodalCovariance ((Finset.univ.erase j).erase k) x 2 z t +
          (2 * x j * x k) * Polynomial.eval z (Lagrange.nodal ((Finset.univ.erase j).erase k) x) *
            Polynomial.eval t (Lagrange.nodal ((Finset.univ.erase j).erase k) x)) := by
  rw [nodal_erase_left_factor N x j k hjk, nodal_erase_right_factor N x j k hjk,
    secondBezoutBilinear_linear_factors]
  have hc : (N : R) - 1 - 1 = ((((Finset.univ : Finset (Fin N)).erase j).erase k).card : R) := by
    rw [cast_card_erase_erase_univ N j k hjk]
    ring
  rw [hc, secondBezoutBilinear_nodal]
  ring

lemma firstBezoutBilinear_erase_diagonal {R : Type*} [CommRing R]
    (N : ℕ) (x : Fin N → R) (j : Fin N) (z t : R) :
    firstBezoutBilinear (Lagrange.nodal (Finset.univ.erase j) x)
        (Lagrange.nodal (Finset.univ.erase j) x) z t =
      (z - t) * mixedNodalCovariance N x 1 j j z t := by
  rw [firstBezoutBilinear_nodal, mixedNodalCovariance_diagonal]

lemma secondBezoutBilinear_erase_diagonal {R : Type*} [CommRing R]
    (N : ℕ) (x : Fin N → R) (j : Fin N) (z t : R) :
    secondBezoutBilinear ((N : R) - 1) (Lagrange.nodal (Finset.univ.erase j) x)
        (Lagrange.nodal (Finset.univ.erase j) x) z t =
      (z - t) * mixedNodalCovariance N x 2 j j z t := by
  rw [← cast_card_erase_univ N j, secondBezoutBilinear_nodal, mixedNodalCovariance_diagonal]

lemma firstBezoutBilinear_erase_pair_covariance {R : Type*} [CommRing R]
    (N : ℕ) (x : Fin N → R) (j k : Fin N) (hjk : j ≠ k) (z t : R) :
    firstBezoutBilinear (Lagrange.nodal (Finset.univ.erase j) x)
        (Lagrange.nodal (Finset.univ.erase k) x) z t +
      firstBezoutBilinear (Lagrange.nodal (Finset.univ.erase k) x)
        (Lagrange.nodal (Finset.univ.erase j) x) z t =
      (z - t) * (mixedNodalCovariance N x 1 j k z t + mixedNodalCovariance N x 1 k j z t +
        (x j + x k) * Polynomial.eval z (Lagrange.nodal ((Finset.univ.erase j).erase k) x) *
          Polynomial.eval t (Lagrange.nodal ((Finset.univ.erase j).erase k) x)) := by
  rw [firstBezoutBilinear_erase_pair N x j k hjk,
    mixedNodalCovariance_offDiagonal N x 1 j k hjk,
    mixedNodalCovariance_offDiagonal N x 1 k j (Ne.symm hjk)]
  simp only [Finset.erase_right_comm]
  ring

lemma secondBezoutBilinear_erase_pair_covariance {R : Type*} [CommRing R]
    (N : ℕ) (x : Fin N → R) (j k : Fin N) (hjk : j ≠ k) (z t : R) :
    secondBezoutBilinear ((N : R) - 1) (Lagrange.nodal (Finset.univ.erase j) x)
        (Lagrange.nodal (Finset.univ.erase k) x) z t +
      secondBezoutBilinear ((N : R) - 1) (Lagrange.nodal (Finset.univ.erase k) x)
        (Lagrange.nodal (Finset.univ.erase j) x) z t =
      (z - t) * (mixedNodalCovariance N x 2 j k z t + mixedNodalCovariance N x 2 k j z t +
        (2 * x j * x k) * Polynomial.eval z (Lagrange.nodal ((Finset.univ.erase j).erase k) x) *
          Polynomial.eval t (Lagrange.nodal ((Finset.univ.erase j).erase k) x)) := by
  rw [secondBezoutBilinear_erase_pair N x j k hjk,
    mixedNodalCovariance_offDiagonal N x 2 j k hjk,
    mixedNodalCovariance_offDiagonal N x 2 k j (Ne.symm hjk)]
  simp only [Finset.erase_right_comm]
  ring

end LaguerreGeneral.Internal
