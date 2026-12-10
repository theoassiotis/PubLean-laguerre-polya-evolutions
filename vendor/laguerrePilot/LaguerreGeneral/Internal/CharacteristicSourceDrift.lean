module

public import LaguerreGeneral.Internal.StateCharacteristicCalculus
public import LaguerreGeneral.Internal.CharacteristicInteraction
import Mathlib.Tactic

public section

open scoped BigOperators
open Polynomial

namespace LaguerreGeneral.Internal

lemma b1Expr_nodal (N : ℕ) (s : Finset (Fin N)) (z : ℝ) (x : Fin N → ℝ) :
    b1Expr N (fun y => Polynomial.eval z (Lagrange.nodal s y)) x =
      -Polynomial.eval z (Lagrange.nodal s x).derivative := by
  simp only [b1Expr, partialExpr_nodal, Lagrange.derivative_nodal, Polynomial.eval_finsetSum,
    ← Finset.sum_neg_distrib]
  rw [← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]

lemma b3Expr_nodal (N : ℕ) (s : Finset (Fin N)) (z : ℝ) (x : Fin N → ℝ) :
    b3Expr N (fun y => Polynomial.eval z (Lagrange.nodal s y)) x =
      (s.card : ℝ) * Polynomial.eval z (Lagrange.nodal s x) -
        z * Polynomial.eval z (Lagrange.nodal s x).derivative := by
  have hsum : (∑ i ∈ s, x i * (-Polynomial.eval z (Lagrange.nodal (s.erase i) x))) =
      (s.card : ℝ) * Polynomial.eval z (Lagrange.nodal s x) -
        z * Polynomial.eval z (Lagrange.nodal s x).derivative := by
    rw [show (s.card : ℝ) * Polynomial.eval z (Lagrange.nodal s x) =
      ∑ _i ∈ s, Polynomial.eval z (Lagrange.nodal s x) by simp,
      Lagrange.derivative_nodal, Polynomial.eval_finsetSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [eval_nodal_factor s x z i hi]
    ring
  rw [b3Expr]
  simp only [partialExpr_nodal, mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  simpa only [Finset.filter_mem_eq_inter, Finset.univ_inter] using hsum

lemma b2Expr_nodal_univ (N : ℕ) (θ z : ℝ) (x : Fin N → ℝ) (hx : Function.Injective x) :
    b2Expr N θ (fun y => Polynomial.eval z (Lagrange.nodal Finset.univ y)) x =
      -θ * z * Polynomial.eval z (Lagrange.nodal Finset.univ x).derivative.derivative := by
  have h := two_mul_nodalInteraction_one Finset.univ x (fun _ _ _ _ h => hx h) z
  simp only [b2Expr, secondPartialExpr_nodal, mul_zero, Finset.sum_const_zero, zero_add,
    partialExpr_nodal, Finset.mem_univ, ite_true, Finset.sum_mul]
  simp only [nodalInteraction, pow_one] at h
  linear_combination θ * h

lemma jackDifferentialExpr_nodal_univ (N : ℕ) (θ z : ℝ) (x : Fin N → ℝ)
    (hx : Function.Injective x) :
    jackDifferentialExpr N θ (fun y => Polynomial.eval z (Lagrange.nodal Finset.univ y)) x =
      θ * ((N : ℝ) * ((N : ℝ) - 1) * Polynomial.eval z (Lagrange.nodal Finset.univ x) -
        z ^ 2 * Polynomial.eval z (Lagrange.nodal Finset.univ x).derivative.derivative) := by
  have h := two_mul_nodalInteraction_two Finset.univ x (fun _ _ _ _ h => hx h) z
  simp only [jackDifferentialExpr, secondPartialExpr_nodal, mul_zero, Finset.sum_const_zero, zero_add,
    partialExpr_nodal, Finset.mem_univ, ite_true, Finset.sum_mul]
  simp only [nodalInteraction, Finset.card_univ, Fintype.card_fin] at h
  linear_combination θ * h

/-- In an omitted-node product, the full source interaction separates into its
internal interaction and the one interaction with the omitted node. -/
lemma full_nodalInteraction_erase (N m : ℕ) (x : Fin N → ℝ) (z : ℝ) (i : Fin N) :
    (∑ j : Fin N, (∑ k ∈ Finset.univ.erase j, x j ^ m / (x j - x k)) *
      (if j ∈ Finset.univ.erase i then
        -Polynomial.eval z (Lagrange.nodal ((Finset.univ.erase i).erase j) x) else 0)) =
      nodalInteraction (Finset.univ.erase i) x m z +
        ∑ j ∈ Finset.univ.erase i, x j ^ m / (x j - x i) *
          (-Polynomial.eval z (Lagrange.nodal ((Finset.univ.erase i).erase j) x)) := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp only [Finset.notMem_erase, ite_false, mul_zero, add_zero, nodalInteraction]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  have hi : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨Ne.symm hji, Finset.mem_univ i⟩
  simp only [hj, ite_true]
  rw [← Finset.add_sum_erase _ _ hi, add_mul, Finset.sum_mul, Finset.erase_right_comm]
  ring

lemma b2Expr_nodal_erase (N : ℕ) (θ z : ℝ) (x : Fin N → ℝ)
    (hx : Function.Injective x) (i : Fin N) :
    b2Expr N θ (fun y => Polynomial.eval z (Lagrange.nodal (Finset.univ.erase i) y)) x =
      -θ * z * Polynomial.eval z (Lagrange.nodal (Finset.univ.erase i) x).derivative.derivative +
        2 * θ * ∑ j ∈ Finset.univ.erase i, x j / (x j - x i) *
          (-Polynomial.eval z (Lagrange.nodal ((Finset.univ.erase i).erase j) x)) := by
  have h := two_mul_nodalInteraction_one (Finset.univ.erase i) x (fun _ _ _ _ h => hx h) z
  simp only [b2Expr, secondPartialExpr_nodal, mul_zero, Finset.sum_const_zero, zero_add,
    partialExpr_nodal]
  have hfull := full_nodalInteraction_erase N 1 x z i
  simp only [pow_one] at hfull
  rw [hfull]
  linear_combination θ * h

lemma jackDifferentialExpr_nodal_erase (N : ℕ) (θ z : ℝ) (x : Fin N → ℝ)
    (hx : Function.Injective x) (i : Fin N) :
    jackDifferentialExpr N θ (fun y => Polynomial.eval z (Lagrange.nodal (Finset.univ.erase i) y)) x =
      θ * ((((Finset.univ.erase i).card : ℕ) : ℝ) *
        ((((Finset.univ.erase i).card : ℕ) : ℝ) - 1) *
          Polynomial.eval z (Lagrange.nodal (Finset.univ.erase i) x) -
        z ^ 2 * Polynomial.eval z (Lagrange.nodal (Finset.univ.erase i) x).derivative.derivative) +
        2 * θ * ∑ j ∈ Finset.univ.erase i, x j ^ 2 / (x j - x i) *
          (-Polynomial.eval z (Lagrange.nodal ((Finset.univ.erase i).erase j) x)) := by
  have h := two_mul_nodalInteraction_two (Finset.univ.erase i) x (fun _ _ _ _ h => hx h) z
  simp only [jackDifferentialExpr, secondPartialExpr_nodal, mul_zero, Finset.sum_const_zero, zero_add,
    partialExpr_nodal]
  rw [full_nodalInteraction_erase]
  linear_combination θ * h

end LaguerreGeneral.Internal
