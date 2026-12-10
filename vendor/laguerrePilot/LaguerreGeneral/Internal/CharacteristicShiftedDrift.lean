module

public import LaguerreGeneral.Internal.CharacteristicSourceDrift
import Mathlib.Tactic

public section

open scoped BigOperators
open Polynomial

namespace LaguerreGeneral.Internal

lemma b2Expr_nodal_erase_shift (N : ℕ) (θ z : ℝ) (x : Fin N → ℝ)
    (hx : Function.Injective x) (i : Fin N) :
    b2Expr N θ (fun y => Polynomial.eval z (Lagrange.nodal (Finset.univ.erase i) y)) x -
      θ * b1Expr N (fun y => Polynomial.eval z (Lagrange.nodal (Finset.univ.erase i) y)) x =
      -θ * z * Polynomial.eval z (Lagrange.nodal (Finset.univ.erase i) x).derivative.derivative +
        θ * ∑ j ∈ Finset.univ.erase i, (x i + x j) / (x i - x j) *
          Polynomial.eval z (Lagrange.nodal ((Finset.univ.erase i).erase j) x) := by
  rw [b2Expr_nodal_erase N θ z x hx, b1Expr_nodal,
    Lagrange.derivative_nodal, Polynomial.eval_finsetSum]
  have hpair : (2 * ∑ j ∈ Finset.univ.erase i, x j / (x j - x i) *
      (-Polynomial.eval z (Lagrange.nodal ((Finset.univ.erase i).erase j) x))) +
      (∑ j ∈ Finset.univ.erase i,
        Polynomial.eval z (Lagrange.nodal ((Finset.univ.erase i).erase j) x)) =
      ∑ j ∈ Finset.univ.erase i, (x i + x j) / (x i - x j) *
        Polynomial.eval z (Lagrange.nodal ((Finset.univ.erase i).erase j) x) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hgap : x i ≠ x j := fun h => (Finset.mem_erase.mp hj).1 (hx h).symm
    field_simp [sub_ne_zero.mpr hgap, sub_ne_zero.mpr (Ne.symm hgap)]
    ring
  linear_combination θ * hpair

lemma jackDifferentialExpr_nodal_erase_shift (N : ℕ) (θ z : ℝ) (x : Fin N → ℝ)
    (hx : Function.Injective x) (i : Fin N) :
    jackDifferentialExpr N θ
        (fun y => Polynomial.eval z (Lagrange.nodal (Finset.univ.erase i) y)) x -
      2 * θ * b3Expr N (fun y => Polynomial.eval z (Lagrange.nodal (Finset.univ.erase i) y)) x =
      θ * ((((Finset.univ.erase i).card : ℕ) : ℝ) *
        ((((Finset.univ.erase i).card : ℕ) : ℝ) - 1) *
          Polynomial.eval z (Lagrange.nodal (Finset.univ.erase i) x) -
        z ^ 2 * Polynomial.eval z (Lagrange.nodal (Finset.univ.erase i) x).derivative.derivative) +
        2 * θ * ∑ j ∈ Finset.univ.erase i, x i * x j / (x i - x j) *
          Polynomial.eval z (Lagrange.nodal ((Finset.univ.erase i).erase j) x) := by
  rw [jackDifferentialExpr_nodal_erase N θ z x hx]
  have hb3 : b3Expr N (fun y => Polynomial.eval z (Lagrange.nodal (Finset.univ.erase i) y)) x =
      ∑ j ∈ Finset.univ.erase i, x j *
        (-Polynomial.eval z (Lagrange.nodal ((Finset.univ.erase i).erase j) x)) := by
    simp only [b3Expr, partialExpr_nodal, mul_ite, mul_zero]
    rw [← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hb3]
  have hpair : (∑ j ∈ Finset.univ.erase i, x j ^ 2 / (x j - x i) *
      (-Polynomial.eval z (Lagrange.nodal ((Finset.univ.erase i).erase j) x))) -
      (∑ j ∈ Finset.univ.erase i, x j *
        (-Polynomial.eval z (Lagrange.nodal ((Finset.univ.erase i).erase j) x))) =
      ∑ j ∈ Finset.univ.erase i, x i * x j / (x i - x j) *
        Polynomial.eval z (Lagrange.nodal ((Finset.univ.erase i).erase j) x) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hgap : x i ≠ x j := fun h => (Finset.mem_erase.mp hj).1 (hx h).symm
    field_simp [sub_ne_zero.mpr hgap, sub_ne_zero.mpr (Ne.symm hgap)]
    ring
  linear_combination 2 * θ * hpair

end LaguerreGeneral.Internal
