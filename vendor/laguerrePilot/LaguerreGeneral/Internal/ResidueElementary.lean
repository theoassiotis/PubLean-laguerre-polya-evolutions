module

public import LaguerreGeneral.Internal.ResidueCoordinates
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
open Polynomial Finset

namespace LaguerreGeneral.Internal

/-- The elementary symmetric function of the upper nodes with one node omitted. -/
noncomputable def omittedElementary (n k : ℕ) (x : Fin (n + 1) → ℝ)
    (j : Fin (n + 1)) : ℝ :=
  ∑ s ∈ (Finset.univ.erase j).powersetCard k, ∏ i ∈ s, x i

lemma nodal_coeff_card_sub {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (x : ι → ℝ) (k : ℕ) (hk : k ≤ s.card) :
    (Lagrange.nodal s x).coeff (s.card - k) =
      (-1 : ℝ) ^ k * ∑ t ∈ s.powersetCard k, ∏ i ∈ t, x i := by
  have h := Multiset.prod_X_sub_C_coeff (s.val.map x) (k := s.card - k) (by
    simpa only [Multiset.card_map, ← Finset.card_def] using Nat.sub_le s.card k)
  rw [Multiset.card_map, ← Finset.card_def, Nat.sub_sub_self hk, Finset.esymm_map_val] at h
  simpa only [Lagrange.nodal, Finset.prod, Multiset.map_map, Function.comp_def] using h

lemma eval_esymm_eq_sum (n k : ℕ) (y : Fin n → ℝ) :
    MvPolynomial.eval y (MvPolynomial.esymm (Fin n) ℝ k) =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ s, y i := by
  simp only [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.eval_X]

/-- Coefficients of the proved characteristic-polynomial identity express every
lower elementary symmetric function as a weight-linear upper polynomial. -/
lemma elementary_eq_residue_sum (n : ℕ) (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (y : Fin n → ℝ) (k : ℕ) (hk : k ≤ n) :
    MvPolynomial.eval y (MvPolynomial.esymm (Fin n) ℝ k) =
      ∑ j, residueWeightExpr n x y j * omittedElementary n k x j := by
  have hc := congrArg (fun P : Polynomial ℝ => P.coeff (n - k))
    (lower_nodal_eq_residue_sum n x hx y)
  have hlower : (Lagrange.nodal (Finset.univ : Finset (Fin n)) y).coeff (n - k) =
      (-1 : ℝ) ^ k * MvPolynomial.eval y (MvPolynomial.esymm (Fin n) ℝ k) := by
    rw [eval_esymm_eq_sum]
    simpa only [Finset.card_univ, Fintype.card_fin] using nodal_coeff_card_sub Finset.univ y k
      (by simpa only [Finset.card_univ, Fintype.card_fin] using hk)
  have hupper (j : Fin (n + 1)) : (Lagrange.nodal (Finset.univ.erase j) x).coeff (n - k) =
      (-1 : ℝ) ^ k * omittedElementary n k x j := by
    have hcard : (Finset.univ.erase j).card = n := by simp only [Finset.card_erase_of_mem
      (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
    simpa only [hcard, omittedElementary] using nodal_coeff_card_sub (Finset.univ.erase j) x k
      (by simpa only [hcard] using hk)
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, hlower, hupper] at hc
  apply mul_left_cancel₀ (pow_ne_zero k (neg_ne_zero.mpr (one_ne_zero : (1 : ℝ) ≠ 0)))
  rw [Finset.mul_sum]
  exact hc.trans (Finset.sum_congr rfl (fun j _ => by ring))

end LaguerreGeneral.Internal
