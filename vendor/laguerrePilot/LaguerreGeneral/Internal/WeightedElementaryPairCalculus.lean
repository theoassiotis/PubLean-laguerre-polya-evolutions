module

public import LaguerreGeneral.Internal.WeightedCharacteristicCoefficientCalculus
public import LaguerreGeneral.Internal.DirichletSecondOrder
public import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
open Polynomial MvPolynomial

namespace LaguerreGeneral.Internal

/-- Fix the upper nodes in one elementary root coefficient, retaining all weight variables. -/
noncomputable def specializedWeightedElementary (n k : ℕ) (x : Fin (n + 1) → ℝ) :
    MvPolynomial (Fin (n + 1)) ℝ :=
  MvPolynomial.eval (fun i => MvPolynomial.C (x i)) (weightedElementaryPolynomial n k)

lemma eval_specializedWeightedElementary (n k : ℕ) (x w : Fin (n + 1) → ℝ) :
    MvPolynomial.eval w (specializedWeightedElementary n k x) =
      MvPolynomial.eval₂ (MvPolynomial.eval w) x (weightedElementaryPolynomial n k) :=
  eval_specialize_upper n (weightedElementaryPolynomial n k) x w

lemma specializedWeightedElementary_eq_linear (n k : ℕ) (x : Fin (n + 1) → ℝ) :
    specializedWeightedElementary n k x =
      ∑ j : Fin (n + 1), MvPolynomial.X j * MvPolynomial.C (omittedElementary n k x j) := by
  apply MvPolynomial.funext
  intro w
  rw [eval_specializedWeightedElementary, eval₂_weightedElementaryPolynomial]
  simp only [map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]

lemma pderiv_specializedWeightedElementary (n k : ℕ) (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    MvPolynomial.pderiv i (specializedWeightedElementary n k x) = MvPolynomial.C (omittedElementary n k x i) := by
  classical
  rw [specializedWeightedElementary_eq_linear]
  simp only [map_sum, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply,
    MvPolynomial.pderiv_C, mul_zero, add_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma pairDerivative_specializedWeightedElementary (n k : ℕ) (x : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) :
    weightPairDerivative n i j (specializedWeightedElementary n k x) =
      MvPolynomial.C (omittedElementary n k x i - omittedElementary n k x j) := by
  rw [weightPairDerivative, pderiv_specializedWeightedElementary,
    pderiv_specializedWeightedElementary, ← map_sub]

lemma secondPairDerivative_specializedWeightedElementary (n k : ℕ) (x : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) :
    weightPairDerivative n i j (weightPairDerivative n i j (specializedWeightedElementary n k x)) = 0 := by
  rw [pairDerivative_specializedWeightedElementary]
  simp only [weightPairDerivative, MvPolynomial.pderiv_C, sub_self]

lemma omitted_nodal_coeff (n k : ℕ) (hk : k ≤ n) (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    (Lagrange.nodal (Finset.univ.erase i) x).coeff (n - k) = (-1 : ℝ) ^ k * omittedElementary n k x i := by
  have hcard : ((Finset.univ : Finset (Fin (n + 1))).erase i).card = n := by
    simp only [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, Nat.add_sub_cancel]
  simpa only [hcard, omittedElementary] using
    nodal_coeff_card_sub_ring (Finset.univ.erase i) x k (by simpa only [hcard] using hk)

lemma nodal_erase_sub_factor {R : Type*} [CommRing R]
    (N : ℕ) (x : Fin N → R) (i j : Fin N) (hij : i ≠ j) :
    Lagrange.nodal (Finset.univ.erase i) x - Lagrange.nodal (Finset.univ.erase j) x =
      Polynomial.C (x i - x j) * Lagrange.nodal ((Finset.univ.erase i).erase j) x := by
  rw [nodal_erase_left_factor N x i j hij, nodal_erase_right_factor N x i j hij, Polynomial.C_sub]
  ring

/-- The tangent weight derivative is the signed deleted-two-root coefficient times the upper gap. -/
lemma eval_pairDerivative_weightedElementary_eq_nodal_coeff (n k : ℕ) (hk : k ≤ n)
    (x w : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) (hij : i ≠ j) :
    (-1 : ℝ) ^ k * MvPolynomial.eval w (weightPairDerivative n i j (specializedWeightedElementary n k x)) =
      (x i - x j) * (Lagrange.nodal ((Finset.univ.erase i).erase j) x).coeff (n - k) := by
  have h := congrArg (fun p : Polynomial ℝ => p.coeff (n - k)) (nodal_erase_sub_factor (n + 1) x i j hij)
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, omitted_nodal_coeff n k hk x i,
    omitted_nodal_coeff n k hk x j] at h
  rw [pairDerivative_specializedWeightedElementary, MvPolynomial.eval_C]
  calc
    _ = (-1 : ℝ) ^ k * omittedElementary n k x i - (-1 : ℝ) ^ k * omittedElementary n k x j := by ring
    _ = _ := h

lemma eval_pairSecondOrder_specializedWeightedElementary (n k : ℕ) (θ : ℝ)
    (x w : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) :
    MvPolynomial.eval w (dirichletPairSecondOrderPolynomial n θ i j (specializedWeightedElementary n k x)) =
      -θ * (w i - w j) * (omittedElementary n k x i - omittedElementary n k x j) := by
  rw [dirichletPairSecondOrderPolynomial, secondPairDerivative_specializedWeightedElementary,
    pairDerivative_specializedWeightedElementary]
  simp only [mul_zero, zero_sub, map_neg, map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
  ring

end LaguerreGeneral.Internal
