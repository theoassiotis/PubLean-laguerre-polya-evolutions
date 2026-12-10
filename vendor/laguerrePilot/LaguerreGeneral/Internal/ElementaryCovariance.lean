module

public import LaguerreGeneral.Internal.WeightedElementaryPairCalculus
import Mathlib.Tactic

public section

open scoped BigOperators
open Polynomial MvPolynomial

namespace LaguerreGeneral.Internal

/-- The full elementary-coordinate covariance contraction at the actual residue weights. -/
lemma elementary_covariance_residue_one (n : ℕ) (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (y : Fin n → ℝ) (k l : Fin n) :
    (∑ a : Fin n, y a ^ 1 * MvPolynomial.eval y (MvPolynomial.pderiv a (MvPolynomial.esymm (Fin n) ℝ (k.val + 1))) *
      MvPolynomial.eval y (MvPolynomial.pderiv a (MvPolynomial.esymm (Fin n) ℝ (l.val + 1)))) =
    (∑ i : Fin (n + 1), x i ^ 1 * MvPolynomial.eval₂ (MvPolynomial.eval (residueWeightExpr n x y)) x
      (MvPolynomial.pderiv i (weightedElementaryPolynomial n (k.val + 1))) *
        MvPolynomial.eval₂ (MvPolynomial.eval (residueWeightExpr n x y)) x
          (MvPolynomial.pderiv i (weightedElementaryPolynomial n (l.val + 1)))) +
    ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.filter (fun j => i < j),
      (residueWeightExpr n x y i * residueWeightExpr n x y j * (x i + x j) / (x i - x j) ^ 2) *
        MvPolynomial.eval (residueWeightExpr n x y) (weightPairDerivative n i j
          (specializedWeightedElementary n (k.val + 1) x)) *
        MvPolynomial.eval (residueWeightExpr n x y) (weightPairDerivative n i j
          (specializedWeightedElementary n (l.val + 1) x)) := by
  let w := residueWeightExpr n x y
  let σ : Fin n → ℝ := fun s => (-1 : ℝ) ^ (s.val + 1)
  let L : Fin n → Fin n → ℝ := fun a s =>
    MvPolynomial.eval y (MvPolynomial.pderiv a (MvPolynomial.esymm (Fin n) ℝ (s.val + 1)))
  let U : Fin (n + 1) → Fin n → ℝ := fun i s =>
    MvPolynomial.eval₂ (MvPolynomial.eval w) x (MvPolynomial.pderiv i (weightedElementaryPolynomial n (s.val + 1)))
  let V : Fin (n + 1) → Fin (n + 1) → Fin n → ℝ := fun i j s =>
    MvPolynomial.eval w (weightPairDerivative n i j (specializedWeightedElementary n (s.val + 1) x))
  let c := σ k * σ l
  have hc : c ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
  have hs (s : Fin n) : s.val + 1 ≤ n := Nat.succ_le_of_lt s.isLt
  have hL (a : Fin n) (s : Fin n) :
      (Lagrange.nodal (Finset.univ.erase a) y).coeff (n - (s.val + 1)) = -(σ s * L a s) := by
    have h := eval_pderiv_esymm_eq_nodal_coeff n (s.val + 1) (hs s) y a
    change σ s * L a s = -(Lagrange.nodal (Finset.univ.erase a) y).coeff (n - (s.val + 1)) at h
    linarith only [h]
  have hU (i : Fin (n + 1)) (s : Fin n) :
      (weightedNodalGradientPolynomial (n + 1) x w i).coeff (n - (s.val + 1)) = -(σ s * U i s) := by
    have h := eval₂_pderiv_weightedElementary_eq_nodal_coeff n (s.val + 1) (hs s) x w i
    change σ s * U i s = -(weightedNodalGradientPolynomial (n + 1) x w i).coeff (n - (s.val + 1)) at h
    linarith only [h]
  have hP (i j : Fin (n + 1)) (hij : i < j) (s : Fin n) :
      (Lagrange.nodal ((Finset.univ.erase i).erase j) x).coeff (n - (s.val + 1)) =
        σ s * V i j s / (x i - x j) := by
    have hgap : x i - x j ≠ 0 := sub_ne_zero.mpr (hx hij).ne
    have h := eval_pairDerivative_weightedElementary_eq_nodal_coeff n (s.val + 1) (hs s) x w i j (ne_of_lt hij)
    change σ s * V i j s = (x i - x j) *
      (Lagrange.nodal ((Finset.univ.erase i).erase j) x).coeff (n - (s.val + 1)) at h
    apply (eq_div_iff hgap).mpr
    rw [mul_comm]
    exact h.symm
  have h := residue_covariance_coefficients_one n x hx y (n - (k.val + 1)) (n - (l.val + 1))
  have hleft : (∑ a : Fin n, y a ^ 1 *
      (Lagrange.nodal (Finset.univ.erase a) y).coeff (n - (k.val + 1)) *
        (Lagrange.nodal (Finset.univ.erase a) y).coeff (n - (l.val + 1))) =
      c * ∑ a : Fin n, y a ^ 1 * L a k * L a l := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [hL a k, hL a l]
    dsimp only [c]
    ring
  have hupper : (∑ i : Fin (n + 1), x i ^ 1 *
      (weightedNodalGradientPolynomial (n + 1) x w i).coeff (n - (k.val + 1)) *
        (weightedNodalGradientPolynomial (n + 1) x w i).coeff (n - (l.val + 1))) =
      c * ∑ i : Fin (n + 1), x i ^ 1 * U i k * U i l := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hU i k, hU i l]
    dsimp only [c]
    ring
  have hpairs : (∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.filter (fun j => i < j),
      w i * w j * (x i + x j) *
        (Lagrange.nodal ((Finset.univ.erase i).erase j) x).coeff (n - (k.val + 1)) *
          (Lagrange.nodal ((Finset.univ.erase i).erase j) x).coeff (n - (l.val + 1))) =
      c * ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (w i * w j * (x i + x j) / (x i - x j) ^ 2) * V i j k * V i j l := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j hj
    have hij := (Finset.mem_filter.mp hj).2
    have hgap : x i - x j ≠ 0 := sub_ne_zero.mpr (hx hij).ne
    rw [hP i j hij k, hP i j hij l]
    dsimp only [c]
    field_simp [hgap]
  change (∑ a : Fin n, y a ^ 1 * L a k * L a l) =
    (∑ i : Fin (n + 1), x i ^ 1 * U i k * U i l) +
      ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (w i * w j * (x i + x j) / (x i - x j) ^ 2) * V i j k * V i j l
  rw [hleft, hupper, hpairs] at h
  apply mul_left_cancel₀ hc
  calc
    _ = _ := h
    _ = _ := by ring

/-- The full elementary-coordinate covariance contraction at the actual residue weights. -/
lemma elementary_covariance_residue_two (n : ℕ) (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (y : Fin n → ℝ) (k l : Fin n) :
    (∑ a : Fin n, y a ^ 2 * MvPolynomial.eval y (MvPolynomial.pderiv a (MvPolynomial.esymm (Fin n) ℝ (k.val + 1))) *
      MvPolynomial.eval y (MvPolynomial.pderiv a (MvPolynomial.esymm (Fin n) ℝ (l.val + 1)))) =
    (∑ i : Fin (n + 1), x i ^ 2 * MvPolynomial.eval₂ (MvPolynomial.eval (residueWeightExpr n x y)) x
      (MvPolynomial.pderiv i (weightedElementaryPolynomial n (k.val + 1))) *
        MvPolynomial.eval₂ (MvPolynomial.eval (residueWeightExpr n x y)) x
          (MvPolynomial.pderiv i (weightedElementaryPolynomial n (l.val + 1)))) +
    ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.filter (fun j => i < j),
      (residueWeightExpr n x y i * residueWeightExpr n x y j * (2 * x i * x j) / (x i - x j) ^ 2) *
        MvPolynomial.eval (residueWeightExpr n x y) (weightPairDerivative n i j
          (specializedWeightedElementary n (k.val + 1) x)) *
        MvPolynomial.eval (residueWeightExpr n x y) (weightPairDerivative n i j
          (specializedWeightedElementary n (l.val + 1) x)) := by
  let w := residueWeightExpr n x y
  let σ : Fin n → ℝ := fun s => (-1 : ℝ) ^ (s.val + 1)
  let L : Fin n → Fin n → ℝ := fun a s =>
    MvPolynomial.eval y (MvPolynomial.pderiv a (MvPolynomial.esymm (Fin n) ℝ (s.val + 1)))
  let U : Fin (n + 1) → Fin n → ℝ := fun i s =>
    MvPolynomial.eval₂ (MvPolynomial.eval w) x (MvPolynomial.pderiv i (weightedElementaryPolynomial n (s.val + 1)))
  let V : Fin (n + 1) → Fin (n + 1) → Fin n → ℝ := fun i j s =>
    MvPolynomial.eval w (weightPairDerivative n i j (specializedWeightedElementary n (s.val + 1) x))
  let c := σ k * σ l
  have hc : c ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
  have hs (s : Fin n) : s.val + 1 ≤ n := Nat.succ_le_of_lt s.isLt
  have hL (a : Fin n) (s : Fin n) :
      (Lagrange.nodal (Finset.univ.erase a) y).coeff (n - (s.val + 1)) = -(σ s * L a s) := by
    have h := eval_pderiv_esymm_eq_nodal_coeff n (s.val + 1) (hs s) y a
    change σ s * L a s = -(Lagrange.nodal (Finset.univ.erase a) y).coeff (n - (s.val + 1)) at h
    linarith only [h]
  have hU (i : Fin (n + 1)) (s : Fin n) :
      (weightedNodalGradientPolynomial (n + 1) x w i).coeff (n - (s.val + 1)) = -(σ s * U i s) := by
    have h := eval₂_pderiv_weightedElementary_eq_nodal_coeff n (s.val + 1) (hs s) x w i
    change σ s * U i s = -(weightedNodalGradientPolynomial (n + 1) x w i).coeff (n - (s.val + 1)) at h
    linarith only [h]
  have hP (i j : Fin (n + 1)) (hij : i < j) (s : Fin n) :
      (Lagrange.nodal ((Finset.univ.erase i).erase j) x).coeff (n - (s.val + 1)) =
        σ s * V i j s / (x i - x j) := by
    have hgap : x i - x j ≠ 0 := sub_ne_zero.mpr (hx hij).ne
    have h := eval_pairDerivative_weightedElementary_eq_nodal_coeff n (s.val + 1) (hs s) x w i j (ne_of_lt hij)
    change σ s * V i j s = (x i - x j) *
      (Lagrange.nodal ((Finset.univ.erase i).erase j) x).coeff (n - (s.val + 1)) at h
    apply (eq_div_iff hgap).mpr
    rw [mul_comm]
    exact h.symm
  have h := residue_covariance_coefficients_two n x hx y (n - (k.val + 1)) (n - (l.val + 1))
  have hleft : (∑ a : Fin n, y a ^ 2 *
      (Lagrange.nodal (Finset.univ.erase a) y).coeff (n - (k.val + 1)) *
        (Lagrange.nodal (Finset.univ.erase a) y).coeff (n - (l.val + 1))) =
      c * ∑ a : Fin n, y a ^ 2 * L a k * L a l := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [hL a k, hL a l]
    dsimp only [c]
    ring
  have hupper : (∑ i : Fin (n + 1), x i ^ 2 *
      (weightedNodalGradientPolynomial (n + 1) x w i).coeff (n - (k.val + 1)) *
        (weightedNodalGradientPolynomial (n + 1) x w i).coeff (n - (l.val + 1))) =
      c * ∑ i : Fin (n + 1), x i ^ 2 * U i k * U i l := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hU i k, hU i l]
    dsimp only [c]
    ring
  have hpairs : (∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.filter (fun j => i < j),
      w i * w j * (2 * x i * x j) *
        (Lagrange.nodal ((Finset.univ.erase i).erase j) x).coeff (n - (k.val + 1)) *
          (Lagrange.nodal ((Finset.univ.erase i).erase j) x).coeff (n - (l.val + 1))) =
      c * ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (w i * w j * (2 * x i * x j) / (x i - x j) ^ 2) * V i j k * V i j l := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j hj
    have hij := (Finset.mem_filter.mp hj).2
    have hgap : x i - x j ≠ 0 := sub_ne_zero.mpr (hx hij).ne
    rw [hP i j hij k, hP i j hij l]
    dsimp only [c]
    field_simp [hgap]
  change (∑ a : Fin n, y a ^ 2 * L a k * L a l) =
    (∑ i : Fin (n + 1), x i ^ 2 * U i k * U i l) +
      ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (w i * w j * (2 * x i * x j) / (x i - x j) ^ 2) * V i j k * V i j l
  rw [hleft, hupper, hpairs] at h
  apply mul_left_cancel₀ hc
  calc
    _ = _ := h
    _ = _ := by ring

end LaguerreGeneral.Internal
