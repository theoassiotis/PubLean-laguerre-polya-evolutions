module

public import LaguerreGeneral.Internal.WeightedCharacteristicCovariance
public import LaguerreGeneral.Internal.ResidueCoordinates
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic

public section

open scoped BigOperators
open Polynomial

namespace LaguerreGeneral.Internal

lemma weightedNodalPolynomial_residue (n : ℕ) (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (y : Fin n → ℝ) :
    weightedNodalPolynomial (n + 1) x (residueWeightExpr n x y) = Lagrange.nodal Finset.univ y :=
  (lower_nodal_eq_residue_sum n x hx y).symm

lemma continuous_nodalCovariance_right {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (x : ι → ℝ) (m : ℕ) (z : ℝ) :
    Continuous (fun t : ℝ => nodalCovariance s x m z t) := by
  unfold nodalCovariance
  apply continuous_finsetSum
  intro i _
  exact continuous_const.mul (Lagrange.nodal (s.erase i) x).continuous

lemma continuous_nodalGradientEntry_right (N : ℕ) (x : Fin N → ℝ) (i j : Fin N) :
    Continuous (fun t : ℝ => nodalGradientEntry N x i j t) := by
  by_cases h : i = j
  · simp only [nodalGradientEntry, h, ite_true]
    exact continuous_const
  · simp only [nodalGradientEntry, h, ite_false]
    exact (Lagrange.nodal ((Finset.univ.erase i).erase j) x).continuous

lemma continuous_weightedNodalGradientValue_right (N : ℕ) (x w : Fin N → ℝ) (i : Fin N) :
    Continuous (fun t : ℝ => weightedNodalGradientValue N x w i t) := by
  unfold weightedNodalGradientValue
  apply continuous_finsetSum
  intro j _
  exact continuous_const.mul (continuous_nodalGradientEntry_right N x i j)

lemma continuous_weightedNodalCovariance_right (N : ℕ) (x w : Fin N → ℝ) (m : ℕ) (z : ℝ) :
    Continuous (fun t : ℝ => weightedNodalCovariance N x w m z t) := by
  unfold weightedNodalCovariance
  apply continuous_finsetSum
  intro i _
  exact continuous_const.mul (continuous_weightedNodalGradientValue_right N x w i)

/-- A scalar factor may be removed at its zero by continuity on the real auxiliary parameter. -/
lemma continuous_eq_of_linear_factor (z : ℝ) (f g : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g) (h : ∀ t, (z - t) * f t = (z - t) * g t) : f = g := by
  apply Continuous.ext_on (dense_compl_singleton z) hf hg
  intro t ht
  have htz : t ≠ z := by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using ht
  exact mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm htz)) (h t)

lemma residue_characteristic_covariance_one_factor (n : ℕ)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x) (y : Fin n → ℝ) (z t : ℝ) :
    (z - t) * nodalCovariance (Finset.univ : Finset (Fin n)) y 1 z t =
      (z - t) * (weightedNodalCovariance (n + 1) x (residueWeightExpr n x y) 1 z t +
        ∑ j : Fin (n + 1), ∑ k ∈ Finset.univ.filter (fun k => j < k),
          residueWeightExpr n x y j * residueWeightExpr n x y k *
            ((x j + x k) * Polynomial.eval z (Lagrange.nodal ((Finset.univ.erase j).erase k) x) *
              Polynomial.eval t (Lagrange.nodal ((Finset.univ.erase j).erase k) x))) := by
  have h := weightedNodalCovariance_one_bezout (n + 1) x (residueWeightExpr n x y) z t
  rwa [weightedNodalPolynomial_residue n x hx y, firstBezoutBilinear_nodal] at h

lemma residue_characteristic_covariance_two_factor (n : ℕ)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x) (y : Fin n → ℝ) (z t : ℝ) :
    (z - t) * nodalCovariance (Finset.univ : Finset (Fin n)) y 2 z t =
      (z - t) * (weightedNodalCovariance (n + 1) x (residueWeightExpr n x y) 2 z t +
        ∑ j : Fin (n + 1), ∑ k ∈ Finset.univ.filter (fun k => j < k),
          residueWeightExpr n x y j * residueWeightExpr n x y k *
            ((2 * x j * x k) * Polynomial.eval z (Lagrange.nodal ((Finset.univ.erase j).erase k) x) *
              Polynomial.eval t (Lagrange.nodal ((Finset.univ.erase j).erase k) x))) := by
  have h := weightedNodalCovariance_two_bezout (n + 1) x (residueWeightExpr n x y) z t
  have hc : (((n + 1 : ℕ) : ℝ) - 1) = ((Finset.univ : Finset (Fin n)).card : ℝ) := by
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    ring
  rwa [hc, weightedNodalPolynomial_residue n x hx y, secondBezoutBilinear_nodal] at h

lemma residue_characteristic_covariance_one (n : ℕ)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x) (y : Fin n → ℝ) (z t : ℝ) :
    nodalCovariance (Finset.univ : Finset (Fin n)) y 1 z t =
      weightedNodalCovariance (n + 1) x (residueWeightExpr n x y) 1 z t +
        ∑ j : Fin (n + 1), ∑ k ∈ Finset.univ.filter (fun k => j < k),
          residueWeightExpr n x y j * residueWeightExpr n x y k *
            ((x j + x k) * Polynomial.eval z (Lagrange.nodal ((Finset.univ.erase j).erase k) x) *
              Polynomial.eval t (Lagrange.nodal ((Finset.univ.erase j).erase k) x)) := by
  have hf := continuous_nodalCovariance_right (Finset.univ : Finset (Fin n)) y 1 z
  have hg : Continuous (fun t : ℝ =>
      weightedNodalCovariance (n + 1) x (residueWeightExpr n x y) 1 z t +
        ∑ j : Fin (n + 1), ∑ k ∈ Finset.univ.filter (fun k => j < k),
          residueWeightExpr n x y j * residueWeightExpr n x y k *
            ((x j + x k) * Polynomial.eval z (Lagrange.nodal ((Finset.univ.erase j).erase k) x) *
              Polynomial.eval t (Lagrange.nodal ((Finset.univ.erase j).erase k) x))) := by
    apply (continuous_weightedNodalCovariance_right _ _ _ _ _).add
    apply continuous_finsetSum
    intro j _
    apply continuous_finsetSum
    intro k _
    exact continuous_const.mul (continuous_const.mul (Lagrange.nodal ((Finset.univ.erase j).erase k) x).continuous)
  exact congr_fun (continuous_eq_of_linear_factor z _ _ hf hg
    (residue_characteristic_covariance_one_factor n x hx y z)) t

lemma residue_characteristic_covariance_two (n : ℕ)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x) (y : Fin n → ℝ) (z t : ℝ) :
    nodalCovariance (Finset.univ : Finset (Fin n)) y 2 z t =
      weightedNodalCovariance (n + 1) x (residueWeightExpr n x y) 2 z t +
        ∑ j : Fin (n + 1), ∑ k ∈ Finset.univ.filter (fun k => j < k),
          residueWeightExpr n x y j * residueWeightExpr n x y k *
            ((2 * x j * x k) * Polynomial.eval z (Lagrange.nodal ((Finset.univ.erase j).erase k) x) *
              Polynomial.eval t (Lagrange.nodal ((Finset.univ.erase j).erase k) x)) := by
  have hf := continuous_nodalCovariance_right (Finset.univ : Finset (Fin n)) y 2 z
  have hg : Continuous (fun t : ℝ =>
      weightedNodalCovariance (n + 1) x (residueWeightExpr n x y) 2 z t +
        ∑ j : Fin (n + 1), ∑ k ∈ Finset.univ.filter (fun k => j < k),
          residueWeightExpr n x y j * residueWeightExpr n x y k *
            ((2 * x j * x k) * Polynomial.eval z (Lagrange.nodal ((Finset.univ.erase j).erase k) x) *
              Polynomial.eval t (Lagrange.nodal ((Finset.univ.erase j).erase k) x))) := by
    apply (continuous_weightedNodalCovariance_right _ _ _ _ _).add
    apply continuous_finsetSum
    intro j _
    apply continuous_finsetSum
    intro k _
    exact continuous_const.mul (continuous_const.mul (Lagrange.nodal ((Finset.univ.erase j).erase k) x).continuous)
  exact congr_fun (continuous_eq_of_linear_factor z _ _ hf hg
    (residue_characteristic_covariance_two_factor n x hx y z)) t

end LaguerreGeneral.Internal
