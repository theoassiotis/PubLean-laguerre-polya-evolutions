module

public import LaguerreGeneral.Internal.CoefficientSourceOperator
public import LaguerreGeneral.Internal.ResidueCharacteristicDrift
public import LaguerreGeneral.Internal.WeightedElementaryPairCalculus
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
open Polynomial MvPolynomial

namespace LaguerreGeneral.Internal

/-- The upper characteristic polynomial as a state polynomial, with all weights fixed. -/
noncomputable def fixedWeightCharacteristic (n : ℕ) (w : Fin (n + 1) → ℝ) :
    Polynomial (MvPolynomial (Fin (n + 1)) ℝ) :=
  weightedNodalPolynomial (n + 1) MvPolynomial.X (fun j => MvPolynomial.C (w j))

lemma map_fixedWeightCharacteristic (n : ℕ) (x w : Fin (n + 1) → ℝ) :
    Polynomial.map (MvPolynomial.eval x) (fixedWeightCharacteristic n w) =
      weightedNodalPolynomial (n + 1) x w := by
  simp only [fixedWeightCharacteristic, weightedNodalPolynomial, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C, MvPolynomial.eval_C, map_nodal_eval_variables]

lemma fixedWeightCharacteristic_coeff (n k : ℕ) (hk : k ≤ n) (w : Fin (n + 1) → ℝ) :
    (fixedWeightCharacteristic n w).coeff (n - k) =
      (-1 : MvPolynomial (Fin (n + 1)) ℝ) ^ k *
        MvPolynomial.map (MvPolynomial.eval w) (weightedElementaryPolynomial n k) := by
  apply MvPolynomial.funext
  intro x
  rw [← Polynomial.coeff_map, map_fixedWeightCharacteristic]
  simp only [weightedNodalPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    omitted_nodal_coeff n k hk, map_mul, map_pow, map_neg, map_one]
  rw [← MvPolynomial.eval₂_eq_eval_map, eval₂_weightedElementaryPolynomial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma residue_characteristic_drift_polynomial_one (n : ℕ) (θ : ℝ) (x : Fin (n + 1) → ℝ)
    (hx : StrictMono x) (y : Fin n → ℝ) (hy : Function.Injective y) :
    powerSourceCoefficientOperator (n + 1) 1 θ x (fixedWeightCharacteristic n (residueWeightExpr n x y)) -
      powerSourceCoefficientOperator n 1 θ y
        (Lagrange.nodal Finset.univ (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℝ)) -
      Polynomial.C θ * diagonalCoefficientOperator (n + 1) (fun _ => 0) (fun _ => 1) x
        (fixedWeightCharacteristic n (residueWeightExpr n x y)) =
      Polynomial.C θ * ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.filter (fun j => i < j),
        Polynomial.C ((residueWeightExpr n x y i - residueWeightExpr n x y j) *
          (x i + x j) / (x i - x j)) * Lagrange.nodal ((Finset.univ.erase i).erase j) x := by
  apply Polynomial.funext
  intro z
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum,
    eval_powerSourceCoefficientOperator_one, eval_diagonalCoefficientOperator,
    map_fixedWeightCharacteristic, map_nodal_eval_variables, zero_mul, one_mul,
    Finset.sum_const_zero, zero_add]
  simpa only [b1Expr] using residue_characteristic_drift_one n θ z x hx y hy

lemma residue_characteristic_drift_polynomial_two (n : ℕ) (θ : ℝ) (x : Fin (n + 1) → ℝ)
    (hx : StrictMono x) (y : Fin n → ℝ) (hy : Function.Injective y) :
    powerSourceCoefficientOperator (n + 1) 2 θ x (fixedWeightCharacteristic n (residueWeightExpr n x y)) -
      powerSourceCoefficientOperator n 2 θ y
        (Lagrange.nodal Finset.univ (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℝ)) -
      Polynomial.C (2 * θ) * diagonalCoefficientOperator (n + 1) (fun _ => 0) x x
        (fixedWeightCharacteristic n (residueWeightExpr n x y)) =
      Polynomial.C (2 * θ) * ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.filter (fun j => i < j),
        Polynomial.C ((residueWeightExpr n x y i - residueWeightExpr n x y j) *
          (x i * x j) / (x i - x j)) * Lagrange.nodal ((Finset.univ.erase i).erase j) x := by
  apply Polynomial.funext
  intro z
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum,
    eval_powerSourceCoefficientOperator_two, eval_diagonalCoefficientOperator,
    map_fixedWeightCharacteristic, map_nodal_eval_variables, zero_mul,
    Finset.sum_const_zero, zero_add]
  simpa only [b3Expr] using residue_characteristic_drift_two n θ z x hx y hy

lemma residue_characteristic_drift_coeff_one (n e : ℕ) (θ : ℝ) (x : Fin (n + 1) → ℝ)
    (hx : StrictMono x) (y : Fin n → ℝ) (hy : Function.Injective y) :
    b2Expr (n + 1) θ (fun t => MvPolynomial.eval t
        ((fixedWeightCharacteristic n (residueWeightExpr n x y)).coeff e)) x -
      b2Expr n θ (fun t => MvPolynomial.eval t
        ((Lagrange.nodal Finset.univ (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℝ)).coeff e)) y -
      θ * b1Expr (n + 1) (fun t => MvPolynomial.eval t
        ((fixedWeightCharacteristic n (residueWeightExpr n x y)).coeff e)) x =
      θ * ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (residueWeightExpr n x y i - residueWeightExpr n x y j) *
          (x i + x j) / (x i - x j) * (Lagrange.nodal ((Finset.univ.erase i).erase j) x).coeff e := by
  have h := congrArg (fun P : Polynomial ℝ => P.coeff e)
    (residue_characteristic_drift_polynomial_one n θ x hx y hy)
  simpa only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff,
    coeff_powerSourceCoefficientOperator_one, coeff_diagonalCoefficientOperator,
    zero_mul, one_mul, Finset.sum_const_zero, zero_add, b1Expr] using h

lemma residue_characteristic_drift_coeff_two (n e : ℕ) (θ : ℝ) (x : Fin (n + 1) → ℝ)
    (hx : StrictMono x) (y : Fin n → ℝ) (hy : Function.Injective y) :
    jackDifferentialExpr (n + 1) θ (fun t => MvPolynomial.eval t
        ((fixedWeightCharacteristic n (residueWeightExpr n x y)).coeff e)) x -
      jackDifferentialExpr n θ (fun t => MvPolynomial.eval t
        ((Lagrange.nodal Finset.univ (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℝ)).coeff e)) y -
      2 * θ * b3Expr (n + 1) (fun t => MvPolynomial.eval t
        ((fixedWeightCharacteristic n (residueWeightExpr n x y)).coeff e)) x =
      2 * θ * ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (residueWeightExpr n x y i - residueWeightExpr n x y j) *
          (x i * x j) / (x i - x j) * (Lagrange.nodal ((Finset.univ.erase i).erase j) x).coeff e := by
  have h := congrArg (fun P : Polynomial ℝ => P.coeff e)
    (residue_characteristic_drift_polynomial_two n θ x hx y hy)
  simpa only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff,
    coeff_powerSourceCoefficientOperator_two, coeff_diagonalCoefficientOperator,
    zero_mul, Finset.sum_const_zero, zero_add, b3Expr] using h

end LaguerreGeneral.Internal
