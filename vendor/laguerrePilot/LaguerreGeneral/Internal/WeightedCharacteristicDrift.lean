module

public import LaguerreGeneral.Internal.CharacteristicShiftedDrift
public import LaguerreGeneral.Internal.PolynomialOperatorSums
public import LaguerreGeneral.Internal.WeightedCharacteristic
import Mathlib.Tactic

public section

open scoped BigOperators
open Polynomial

namespace LaguerreGeneral.Internal

lemma weighted_gap_pair_sum (N : ℕ) (x w : Fin N → ℝ)
    (K V : Fin N → Fin N → ℝ) (hK : ∀ i j, K j i = K i j) (hV : ∀ i j, V j i = V i j) :
    (∑ i : Fin N, w i * ∑ j ∈ Finset.univ.erase i, K i j / (x i - x j) * V i j) =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (w i - w j) * K i j / (x i - x j) * V i j := by
  simp only [Finset.mul_sum]
  rw [sum_erase_eq_sum_lt_pair_generic]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hK i j, hV i j, show x j - x i = -(x i - x j) by ring, div_neg]
  ring

lemma eval_weightedNodalPolynomial_state (N : ℕ) (z : ℝ) (x w : Fin N → ℝ) :
    Polynomial.eval z (weightedNodalPolynomial N x w) =
      ∑ j : Fin N, w j * MvPolynomial.eval x
        (stateCharacteristicPolynomial (Finset.univ.erase j) z) := by
  simp only [weightedNodalPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, eval_stateCharacteristicPolynomial]

lemma eval_second_derivative_weightedNodalPolynomial (N : ℕ) (z : ℝ) (x w : Fin N → ℝ) :
    Polynomial.eval z (weightedNodalPolynomial N x w).derivative.derivative =
      ∑ j : Fin N, w j * Polynomial.eval z
        (Lagrange.nodal (Finset.univ.erase j) x).derivative.derivative := by
  simp only [weightedNodalPolynomial, Polynomial.derivative_sum, Polynomial.derivative_C_mul,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]

/-- The B2 shift on the full weighted characteristic polynomial, with weights fixed
under the upper-node source derivatives. No normalization of the weights is assumed. -/
lemma b2Expr_weightedNodal_shift (n : ℕ) (θ z : ℝ) (x w : Fin (n + 1) → ℝ)
    (hx : Function.Injective x) :
    b2Expr (n + 1) θ (fun t => Polynomial.eval z (weightedNodalPolynomial (n + 1) t w)) x -
      θ * b1Expr (n + 1) (fun t => Polynomial.eval z (weightedNodalPolynomial (n + 1) t w)) x =
      -θ * z * Polynomial.eval z (weightedNodalPolynomial (n + 1) x w).derivative.derivative +
        θ * ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.filter (fun j => i < j),
          (w i - w j) * (x i + x j) / (x i - x j) *
            Polynomial.eval z (Lagrange.nodal ((Finset.univ.erase i).erase j) x) := by
  have hF : (fun t => Polynomial.eval z (weightedNodalPolynomial (n + 1) t w)) =
      (fun t => ∑ j : Fin (n + 1), w j * MvPolynomial.eval t
        (stateCharacteristicPolynomial (Finset.univ.erase j) z)) := by
    funext t
    exact eval_weightedNodalPolynomial_state (n + 1) z t w
  rw [hF, b2Expr_polynomial_weighted_sum, b1Expr_polynomial_weighted_sum]
  simp_rw [eval_stateCharacteristicPolynomial]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hsub (a b c d : ℝ) : a * b - c * (a * d) = a * (b - c * d) := by ring
  simp_rw [hsub, b2Expr_nodal_erase_shift (n + 1) θ z x hx]
  simp only [mul_add, Finset.sum_add_distrib]
  rw [eval_second_derivative_weightedNodalPolynomial]
  have hpair := weighted_gap_pair_sum (n + 1) x w (fun i j => x i + x j)
    (fun i j => Polynomial.eval z (Lagrange.nodal ((Finset.univ.erase i).erase j) x))
    (fun i j => add_comm _ _) (fun i j => by rw [Finset.erase_right_comm])
  calc
    _ = -θ * z * (∑ i : Fin (n + 1), w i * Polynomial.eval z
          (Lagrange.nodal (Finset.univ.erase i) x).derivative.derivative) +
        θ * (∑ i : Fin (n + 1), w i * ∑ j ∈ Finset.univ.erase i,
          (x i + x j) / (x i - x j) *
            Polynomial.eval z (Lagrange.nodal ((Finset.univ.erase i).erase j) x)) := by
      apply congrArg₂ (· + ·)
      · simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      · simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
    _ = _ := by
      rw [hpair]
      simp only [mul_add]

/-- The quadratic source shift retains the exact n(n-1) root-count term. -/
lemma jackDifferentialExpr_weightedNodal_shift (n : ℕ) (θ z : ℝ) (x w : Fin (n + 1) → ℝ)
    (hx : Function.Injective x) :
    jackDifferentialExpr (n + 1) θ
        (fun t => Polynomial.eval z (weightedNodalPolynomial (n + 1) t w)) x -
      2 * θ * b3Expr (n + 1) (fun t => Polynomial.eval z (weightedNodalPolynomial (n + 1) t w)) x =
      θ * ((n : ℝ) * ((n : ℝ) - 1) * Polynomial.eval z (weightedNodalPolynomial (n + 1) x w) -
        z ^ 2 * Polynomial.eval z (weightedNodalPolynomial (n + 1) x w).derivative.derivative) +
        2 * θ * ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.filter (fun j => i < j),
          (w i - w j) * (x i * x j) / (x i - x j) *
            Polynomial.eval z (Lagrange.nodal ((Finset.univ.erase i).erase j) x) := by
  have hF : (fun t => Polynomial.eval z (weightedNodalPolynomial (n + 1) t w)) =
      (fun t => ∑ j : Fin (n + 1), w j * MvPolynomial.eval t
        (stateCharacteristicPolynomial (Finset.univ.erase j) z)) := by
    funext t
    exact eval_weightedNodalPolynomial_state (n + 1) z t w
  rw [hF, jackDifferentialExpr_polynomial_weighted_sum, b3Expr_polynomial_weighted_sum]
  simp_rw [eval_stateCharacteristicPolynomial]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hsub (a b c d : ℝ) : a * b - c * (a * d) = a * (b - c * d) := by ring
  simp_rw [hsub, jackDifferentialExpr_nodal_erase_shift (n + 1) θ z x hx]
  simp only [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin, Nat.add_sub_cancel, mul_add, Finset.sum_add_distrib]
  rw [eval_second_derivative_weightedNodalPolynomial]
  have heval : Polynomial.eval z (weightedNodalPolynomial (n + 1) x w) =
      ∑ i : Fin (n + 1), w i * Polynomial.eval z (Lagrange.nodal (Finset.univ.erase i) x) := by
    simp only [weightedNodalPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  rw [heval]
  have hpair := weighted_gap_pair_sum (n + 1) x w (fun i j => x i * x j)
    (fun i j => Polynomial.eval z (Lagrange.nodal ((Finset.univ.erase i).erase j) x))
    (fun i j => mul_comm _ _) (fun i j => by rw [Finset.erase_right_comm])
  calc
    _ = θ * ((n : ℝ) * ((n : ℝ) - 1) *
          (∑ i : Fin (n + 1), w i * Polynomial.eval z (Lagrange.nodal (Finset.univ.erase i) x)) -
        z ^ 2 * (∑ i : Fin (n + 1), w i * Polynomial.eval z
          (Lagrange.nodal (Finset.univ.erase i) x).derivative.derivative)) +
        2 * θ * (∑ i : Fin (n + 1), w i * ∑ j ∈ Finset.univ.erase i,
          (x i * x j) / (x i - x j) *
            Polynomial.eval z (Lagrange.nodal ((Finset.univ.erase i).erase j) x)) := by
      apply congrArg₂ (· + ·)
      · simp only [mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      · simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
    _ = _ := by rw [hpair]

end LaguerreGeneral.Internal
