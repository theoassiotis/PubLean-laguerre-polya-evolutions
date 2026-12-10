module

public import LaguerreGeneral.Internal.CharacteristicDriftCoefficients
public import LaguerreGeneral.Internal.PolynomialOperatorScaling
import Mathlib.Tactic

public section

open scoped BigOperators
open Polynomial MvPolynomial

namespace LaguerreGeneral.Internal

/-- The literal shifted source drift of an elementary coordinate equals its
full-weight tangent-pair drift, at actual residue coordinates. -/
lemma elementary_drift_residue_one (n k : ℕ) (hk : k ≤ n) (θ : ℝ)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x) (y : Fin n → ℝ) (hy : Function.Injective y) :
    b2Expr (n + 1) θ (fun t => MvPolynomial.eval₂ (MvPolynomial.eval (residueWeightExpr n x y)) t
        (weightedElementaryPolynomial n k)) x -
      b2Expr n θ (fun t => MvPolynomial.eval t (MvPolynomial.esymm (Fin n) ℝ k)) y -
      θ * b1Expr (n + 1) (fun t => MvPolynomial.eval₂ (MvPolynomial.eval (residueWeightExpr n x y)) t
        (weightedElementaryPolynomial n k)) x =
      -(∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (x i + x j) / (x i - x j) ^ 2 * MvPolynomial.eval (residueWeightExpr n x y)
          (dirichletPairSecondOrderPolynomial n θ i j (specializedWeightedElementary n k x))) := by
  let w := residueWeightExpr n x y
  have h := residue_characteristic_drift_coeff_one n (n - k) θ x hx y hy
  simp only [fixedWeightCharacteristic_coeff n k hk, nodal_variable_coeff_esymm n k hk,
    map_mul, map_pow, map_neg, map_one] at h
  rw [b2Expr_polynomial_const_mul, b2Expr_polynomial_const_mul,
    b1Expr_polynomial_const_mul] at h
  have hR : (-1 : ℝ) ^ k *
      (-(∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (x i + x j) / (x i - x j) ^ 2 * MvPolynomial.eval w
          (dirichletPairSecondOrderPolynomial n θ i j (specializedWeightedElementary n k x)))) =
      θ * ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (w i - w j) * (x i + x j) / (x i - x j) *
          (Lagrange.nodal ((Finset.univ.erase i).erase j) x).coeff (n - k) := by
    calc
      _ = ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.filter (fun j => i < j),
          (-1 : ℝ) ^ k * (-((x i + x j) / (x i - x j) ^ 2 * MvPolynomial.eval w
            (dirichletPairSecondOrderPolynomial n θ i j (specializedWeightedElementary n k x)))) := by
        simp only [Finset.mul_sum, Finset.sum_neg_distrib, mul_neg]
      _ = _ := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j hj
        have hij : i ≠ j := ne_of_lt (Finset.mem_filter.mp hj).2
        have hgap : x i - x j ≠ 0 := sub_ne_zero.mpr (fun heq => hij (hx.injective heq))
        have hpair := eval_pairDerivative_weightedElementary_eq_nodal_coeff n k hk x w i j hij
        rw [pairDerivative_specializedWeightedElementary, MvPolynomial.eval_C] at hpair
        rw [eval_pairSecondOrder_specializedWeightedElementary]
        calc
          _ = θ * (w i - w j) * (x i + x j) / (x i - x j) ^ 2 *
              ((-1 : ℝ) ^ k * (omittedElementary n k x i - omittedElementary n k x j)) := by ring
          _ = _ := by
            rw [hpair]
            field_simp [hgap]
  apply mul_left_cancel₀ (pow_ne_zero k (by norm_num : (-1 : ℝ) ≠ 0))
  rw [hR]
  simp only [MvPolynomial.eval₂_eq_eval_map]
  linear_combination h

/-- The literal shifted source drift of an elementary coordinate equals its
full-weight tangent-pair drift, at actual residue coordinates. -/
lemma elementary_drift_residue_two (n k : ℕ) (hk : k ≤ n) (θ : ℝ)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x) (y : Fin n → ℝ) (hy : Function.Injective y) :
    jackDifferentialExpr (n + 1) θ (fun t => MvPolynomial.eval₂ (MvPolynomial.eval (residueWeightExpr n x y)) t
        (weightedElementaryPolynomial n k)) x -
      jackDifferentialExpr n θ (fun t => MvPolynomial.eval t (MvPolynomial.esymm (Fin n) ℝ k)) y -
      2 * θ * b3Expr (n + 1) (fun t => MvPolynomial.eval₂ (MvPolynomial.eval (residueWeightExpr n x y)) t
        (weightedElementaryPolynomial n k)) x =
      -(∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (2 * x i * x j) / (x i - x j) ^ 2 * MvPolynomial.eval (residueWeightExpr n x y)
          (dirichletPairSecondOrderPolynomial n θ i j (specializedWeightedElementary n k x))) := by
  let w := residueWeightExpr n x y
  have h := residue_characteristic_drift_coeff_two n (n - k) θ x hx y hy
  simp only [fixedWeightCharacteristic_coeff n k hk, nodal_variable_coeff_esymm n k hk,
    map_mul, map_pow, map_neg, map_one] at h
  rw [jackDifferentialExpr_polynomial_const_mul, jackDifferentialExpr_polynomial_const_mul,
    b3Expr_polynomial_const_mul] at h
  have hR : (-1 : ℝ) ^ k *
      (-(∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (2 * x i * x j) / (x i - x j) ^ 2 * MvPolynomial.eval w
          (dirichletPairSecondOrderPolynomial n θ i j (specializedWeightedElementary n k x)))) =
      2 * θ * ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (w i - w j) * (x i * x j) / (x i - x j) *
          (Lagrange.nodal ((Finset.univ.erase i).erase j) x).coeff (n - k) := by
    calc
      _ = ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.filter (fun j => i < j),
          (-1 : ℝ) ^ k * (-((2 * x i * x j) / (x i - x j) ^ 2 * MvPolynomial.eval w
            (dirichletPairSecondOrderPolynomial n θ i j (specializedWeightedElementary n k x)))) := by
        simp only [Finset.mul_sum, Finset.sum_neg_distrib, mul_neg]
      _ = _ := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j hj
        have hij : i ≠ j := ne_of_lt (Finset.mem_filter.mp hj).2
        have hgap : x i - x j ≠ 0 := sub_ne_zero.mpr (fun heq => hij (hx.injective heq))
        have hpair := eval_pairDerivative_weightedElementary_eq_nodal_coeff n k hk x w i j hij
        rw [pairDerivative_specializedWeightedElementary, MvPolynomial.eval_C] at hpair
        rw [eval_pairSecondOrder_specializedWeightedElementary]
        calc
          _ = 2 * θ * (w i - w j) * (x i * x j) / (x i - x j) ^ 2 *
              ((-1 : ℝ) ^ k * (omittedElementary n k x i - omittedElementary n k x j)) := by ring
          _ = _ := by
            rw [hpair]
            field_simp [hgap]
  apply mul_left_cancel₀ (pow_ne_zero k (by norm_num : (-1 : ℝ) ≠ 0))
  rw [hR]
  simp only [MvPolynomial.eval₂_eq_eval_map]
  linear_combination h

end LaguerreGeneral.Internal
