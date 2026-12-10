module

public import LaguerreGeneral.Internal.WeightedCharacteristicPairs
import Mathlib.Tactic

public section

open scoped BigOperators
open Polynomial

namespace LaguerreGeneral.Internal

/-- The complete weighted characteristic covariance numerator, with the exact pair correction. -/
lemma weightedNodalCovariance_one_bezout {R : Type*} [CommRing R]
    (N : ℕ) (x w : Fin N → R) (z t : R) :
    firstBezoutBilinear (weightedNodalPolynomial N x w) (weightedNodalPolynomial N x w) z t =
      (z - t) * (weightedNodalCovariance N x w 1 z t +
        ∑ j : Fin N, ∑ k ∈ Finset.univ.filter (fun k => j < k),
          w j * w k * ((x j + x k) * Polynomial.eval z (Lagrange.nodal ((Finset.univ.erase j).erase k) x) *
              Polynomial.eval t (Lagrange.nodal ((Finset.univ.erase j).erase k) x))) := by
  rw [firstBezoutBilinear_weighted_diagonal_pairs]
  calc
    _ = (z - t) * ((∑ j : Fin N, w j * w j * mixedNodalCovariance N x 1 j j z t) +
        ∑ j : Fin N, ∑ k ∈ Finset.univ.filter (fun k => j < k),
          w j * w k * (mixedNodalCovariance N x 1 j k z t + mixedNodalCovariance N x 1 k j z t +
            (x j + x k) * Polynomial.eval z (Lagrange.nodal ((Finset.univ.erase j).erase k) x) *
              Polynomial.eval t (Lagrange.nodal ((Finset.univ.erase j).erase k) x))) := by
      conv_rhs =>
        rw [mul_add]
        simp only [Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro j _
        rw [firstBezoutBilinear_erase_diagonal]
        ring
      · apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k hk
        have hjk : j ≠ k := ne_of_lt (Finset.mem_filter.mp hk).2
        rw [firstBezoutBilinear_erase_pair_covariance N x j k hjk]
        ring
    _ = _ := by
      rw [weightedNodalCovariance_diagonal_pairs]
      simp only [mul_add, Finset.sum_add_distrib, mul_assoc]
      ring

/-- The complete weighted characteristic covariance numerator, with the exact pair correction. -/
lemma weightedNodalCovariance_two_bezout {R : Type*} [CommRing R]
    (N : ℕ) (x w : Fin N → R) (z t : R) :
    secondBezoutBilinear ((N : R) - 1) (weightedNodalPolynomial N x w) (weightedNodalPolynomial N x w) z t =
      (z - t) * (weightedNodalCovariance N x w 2 z t +
        ∑ j : Fin N, ∑ k ∈ Finset.univ.filter (fun k => j < k),
          w j * w k * ((2 * x j * x k) * Polynomial.eval z (Lagrange.nodal ((Finset.univ.erase j).erase k) x) *
              Polynomial.eval t (Lagrange.nodal ((Finset.univ.erase j).erase k) x))) := by
  rw [secondBezoutBilinear_weighted_diagonal_pairs]
  calc
    _ = (z - t) * ((∑ j : Fin N, w j * w j * mixedNodalCovariance N x 2 j j z t) +
        ∑ j : Fin N, ∑ k ∈ Finset.univ.filter (fun k => j < k),
          w j * w k * (mixedNodalCovariance N x 2 j k z t + mixedNodalCovariance N x 2 k j z t +
            (2 * x j * x k) * Polynomial.eval z (Lagrange.nodal ((Finset.univ.erase j).erase k) x) *
              Polynomial.eval t (Lagrange.nodal ((Finset.univ.erase j).erase k) x))) := by
      conv_rhs =>
        rw [mul_add]
        simp only [Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro j _
        rw [secondBezoutBilinear_erase_diagonal]
        ring
      · apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k hk
        have hjk : j ≠ k := ne_of_lt (Finset.mem_filter.mp hk).2
        rw [secondBezoutBilinear_erase_pair_covariance N x j k hjk]
        ring
    _ = _ := by
      rw [weightedNodalCovariance_diagonal_pairs]
      simp only [mul_add, Finset.sum_add_distrib, mul_assoc]
      ring

end LaguerreGeneral.Internal
