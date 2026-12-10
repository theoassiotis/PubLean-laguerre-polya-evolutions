module

public import LaguerreGeneral.Internal.PolynomialCoefficientDerivation
public import LaguerreGeneral.Internal.PolynomialCalculus
public import LaguerreGeneral.Internal.CharacteristicBezout
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
open Polynomial MvPolynomial

namespace LaguerreGeneral.Internal

/-- A characteristic product as a polynomial in its state nodes, with the auxiliary parameter fixed. -/
noncomputable def stateCharacteristicPolynomial {ι R : Type*} [DecidableEq ι] [CommRing R]
    (s : Finset ι) (z : R) : MvPolynomial ι R :=
  ∏ i ∈ s, (MvPolynomial.C z - MvPolynomial.X i)

lemma eval_stateCharacteristicPolynomial {ι R : Type*} [DecidableEq ι] [CommRing R]
    (s : Finset ι) (z : R) (x : ι → R) :
    MvPolynomial.eval x (stateCharacteristicPolynomial s z) = Polynomial.eval z (Lagrange.nodal s x) := by
  simp only [stateCharacteristicPolynomial, map_prod, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Lagrange.eval_nodal]

lemma pderiv_stateCharacteristicPolynomial {ι R : Type*} [DecidableEq ι] [CommRing R]
    (s : Finset ι) (z : R) (i : ι) :
    MvPolynomial.pderiv i (stateCharacteristicPolynomial s z) =
      if i ∈ s then -stateCharacteristicPolynomial (s.erase i) z else 0 := by
  have hfactor (j : ι) : MvPolynomial.pderiv i (MvPolynomial.C z - MvPolynomial.X j) =
      if i = j then -1 else 0 := by
    by_cases hij : i = j
    · subst j
      simp only [map_sub, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X_self, zero_sub, ite_true]
    · simp only [map_sub, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X_of_ne (Ne.symm hij),
        sub_self, hij, ite_false]
  rw [stateCharacteristicPolynomial, derivation_finset_prod]
  simp only [hfactor]
  by_cases hi : i ∈ s
  · simp only [hi, ite_true]
    rw [Finset.sum_eq_single i]
    · simp only [ite_true, mul_neg_one, stateCharacteristicPolynomial]
    · intro j _ hji
      simp only [Ne.symm hji, ite_false, mul_zero]
    · exact fun hnot => False.elim (hnot hi)
  · simp only [hi, ite_false]
    apply Finset.sum_eq_zero
    intro j hj
    have hij : i ≠ j := Ne.symm (ne_of_mem_of_not_mem hj hi)
    simp only [hij, ite_false, mul_zero]

lemma second_pderiv_stateCharacteristicPolynomial {ι R : Type*} [DecidableEq ι] [CommRing R]
    (s : Finset ι) (z : R) (i : ι) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv i (stateCharacteristicPolynomial s z)) = 0 := by
  rw [pderiv_stateCharacteristicPolynomial]
  by_cases hi : i ∈ s
  · simp only [hi, ite_true, map_neg, pderiv_stateCharacteristicPolynomial,
      Finset.notMem_erase, ite_false, neg_zero]
  · simp only [hi, ite_false, map_zero]

lemma partialExpr_nodal (N : ℕ) (s : Finset (Fin N)) (z : ℝ) (x : Fin N → ℝ) (i : Fin N) :
    partialExpr N i (fun y => Polynomial.eval z (Lagrange.nodal s y)) x =
      if i ∈ s then -Polynomial.eval z (Lagrange.nodal (s.erase i) x) else 0 := by
  have heq : (fun y => Polynomial.eval z (Lagrange.nodal s y)) =
      fun y => MvPolynomial.eval y (stateCharacteristicPolynomial s z) := by
    funext y
    exact (eval_stateCharacteristicPolynomial s z y).symm
  rw [heq, partialExpr_polynomial_eval, pderiv_stateCharacteristicPolynomial]
  by_cases hi : i ∈ s <;>
    simp only [hi, ite_true, ite_false, map_neg, map_zero, eval_stateCharacteristicPolynomial]

lemma secondPartialExpr_nodal (N : ℕ) (s : Finset (Fin N)) (z : ℝ) (x : Fin N → ℝ) (i : Fin N) :
    partialExpr N i (partialExpr N i (fun y => Polynomial.eval z (Lagrange.nodal s y))) x = 0 := by
  have heq : (fun y => Polynomial.eval z (Lagrange.nodal s y)) =
      fun y => MvPolynomial.eval y (stateCharacteristicPolynomial s z) := by
    funext y
    exact (eval_stateCharacteristicPolynomial s z y).symm
  rw [heq, partialExpr_partialExpr_polynomial_eval, second_pderiv_stateCharacteristicPolynomial, map_zero]

end LaguerreGeneral.Internal
