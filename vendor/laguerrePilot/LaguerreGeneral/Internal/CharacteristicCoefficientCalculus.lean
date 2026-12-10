module

public import LaguerreGeneral.Internal.PolynomialCoefficientDerivation
public import LaguerreGeneral.Internal.PolynomialCalculus
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Tactic

public section

open scoped BigOperators
open Polynomial

namespace LaguerreGeneral.Internal

lemma coefficientDerivation_partial_root_factor {ι R : Type*} [DecidableEq ι] [CommRing R]
    (i j : ι) :
    polynomialCoefficientDerivation (MvPolynomial.pderiv i)
        (Polynomial.X - Polynomial.C (MvPolynomial.X (R := R) j)) = if i = j then -1 else 0 := by
  rw [map_sub, polynomialCoefficientDerivation_X, polynomialCoefficientDerivation_C]
  by_cases h : i = j
  · subst j
    simp only [MvPolynomial.pderiv_X_self, Polynomial.C_1, zero_sub, ite_true]
  · simp only [MvPolynomial.pderiv_X_of_ne (Ne.symm h), Polynomial.C_0, sub_zero, h, ite_false]

/-- An actual coefficientwise node derivative deletes that root with its minus sign. -/
lemma coefficientDerivation_partial_nodal {ι R : Type*} [DecidableEq ι] [CommRing R]
    (s : Finset ι) (i : ι) :
    polynomialCoefficientDerivation (MvPolynomial.pderiv i)
        (Lagrange.nodal s (MvPolynomial.X : ι → MvPolynomial ι R)) =
      if i ∈ s then -Lagrange.nodal (s.erase i) (MvPolynomial.X : ι → MvPolynomial ι R) else 0 := by
  rw [Lagrange.nodal, derivation_finset_prod]
  simp only [coefficientDerivation_partial_root_factor]
  by_cases hi : i ∈ s
  · simp only [hi, ite_true]
    rw [Finset.sum_eq_single i]
    · simp only [ite_true, mul_neg_one, Lagrange.nodal]
    · intro j _ hji
      simp only [Ne.symm hji, ite_false, mul_zero]
    · exact fun hnot => False.elim (hnot hi)
  · simp only [hi, ite_false]
    apply Finset.sum_eq_zero
    intro j hj
    have hij : i ≠ j := Ne.symm (ne_of_mem_of_not_mem hj hi)
    simp only [hij, ite_false, mul_zero]

lemma nodal_coeff_card_sub_ring {ι R : Type*} [DecidableEq ι] [CommRing R]
    (s : Finset ι) (x : ι → R) (k : ℕ) (hk : k ≤ s.card) :
    (Lagrange.nodal s x).coeff (s.card - k) =
      (-1 : R) ^ k * ∑ t ∈ s.powersetCard k, ∏ i ∈ t, x i := by
  have h := Multiset.prod_X_sub_C_coeff (s.val.map x) (k := s.card - k) (by
    simpa only [Multiset.card_map, ← Finset.card_def] using Nat.sub_le s.card k)
  rw [Multiset.card_map, ← Finset.card_def, Nat.sub_sub_self hk, Finset.esymm_map_val] at h
  simpa only [Lagrange.nodal, Finset.prod, Multiset.map_map, Function.comp_def] using h

lemma nodal_variable_coeff_esymm {R : Type*} [CommRing R]
    (n k : ℕ) (hk : k ≤ n) :
    (Lagrange.nodal (Finset.univ : Finset (Fin n))
      (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R)).coeff (n - k) =
        (-1 : MvPolynomial (Fin n) R) ^ k * MvPolynomial.esymm (Fin n) R k := by
  simpa only [Finset.card_univ, Fintype.card_fin, MvPolynomial.esymm] using
    nodal_coeff_card_sub_ring (Finset.univ : Finset (Fin n))
      (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R) k (by simpa only [Finset.card_univ, Fintype.card_fin] using hk)

lemma pderiv_nodal_variable_coeff {ι R : Type*} [DecidableEq ι] [CommRing R]
    (s : Finset ι) (i : ι) (k : ℕ) :
    MvPolynomial.pderiv i ((Lagrange.nodal s (MvPolynomial.X : ι → MvPolynomial ι R)).coeff k) =
      if i ∈ s then -(Lagrange.nodal (s.erase i) (MvPolynomial.X : ι → MvPolynomial ι R)).coeff k else 0 := by
  rw [← polynomialCoefficientDerivation_coeff, coefficientDerivation_partial_nodal]
  by_cases hi : i ∈ s <;> simp only [hi, ite_true, ite_false, Polynomial.coeff_neg, Polynomial.coeff_zero]

lemma map_nodal_eval_variables {ι R : Type*} [DecidableEq ι] [CommRing R]
    (s : Finset ι) (x : ι → R) :
    Polynomial.map (MvPolynomial.eval x) (Lagrange.nodal s (MvPolynomial.X : ι → MvPolynomial ι R)) =
      Lagrange.nodal s x := by
  simp only [Lagrange.nodal, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, MvPolynomial.eval_X]

lemma eval_pderiv_nodal_variable_coeff {ι R : Type*} [DecidableEq ι] [CommRing R]
    (s : Finset ι) (x : ι → R) (i : ι) (k : ℕ) :
    MvPolynomial.eval x (MvPolynomial.pderiv i
      ((Lagrange.nodal s (MvPolynomial.X : ι → MvPolynomial ι R)).coeff k)) =
      if i ∈ s then -(Lagrange.nodal (s.erase i) x).coeff k else 0 := by
  rw [pderiv_nodal_variable_coeff]
  by_cases hi : i ∈ s
  · simp only [hi, ite_true, map_neg]
    rw [← Polynomial.coeff_map, map_nodal_eval_variables]
  · simp only [hi, ite_false, map_zero]

/-- The elementary-coordinate Jacobian is exactly the signed deleted-root coefficient. -/
lemma eval_pderiv_esymm_eq_nodal_coeff {R : Type*} [CommRing R]
    (n k : ℕ) (hk : k ≤ n) (x : Fin n → R) (i : Fin n) :
    (-1 : R) ^ k * MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.esymm (Fin n) R k)) =
      -(Lagrange.nodal (Finset.univ.erase i) x).coeff (n - k) := by
  have h := eval_pderiv_nodal_variable_coeff (Finset.univ : Finset (Fin n)) x i (n - k)
  simp only [Finset.mem_univ, ite_true] at h
  rw [nodal_variable_coeff_esymm n k hk] at h
  simpa only [Derivation.leibniz, Derivation.leibniz_pow, map_neg, Derivation.map_one_eq_zero,
    neg_zero, mul_zero, smul_zero, add_zero, smul_eq_mul, map_mul, map_pow, map_one] using h

lemma map_nodal_ringHom {ι R S : Type*} [DecidableEq ι] [CommRing R] [CommRing S]
    (f : R →+* S) (s : Finset ι) (x : ι → R) :
    Polynomial.map f (Lagrange.nodal s x) = Lagrange.nodal s (fun i => f (x i)) := by
  simp only [Lagrange.nodal, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]

lemma partialExpr_esymm_eq_nodal_coeff (n k : ℕ) (hk : k ≤ n) (x : Fin n → ℝ) (i : Fin n) :
    (-1 : ℝ) ^ k * partialExpr n i (fun y => MvPolynomial.eval y (MvPolynomial.esymm (Fin n) ℝ k)) x =
      -(Lagrange.nodal (Finset.univ.erase i) x).coeff (n - k) := by
  rw [partialExpr_polynomial_eval]
  exact eval_pderiv_esymm_eq_nodal_coeff n k hk x i

end LaguerreGeneral.Internal
