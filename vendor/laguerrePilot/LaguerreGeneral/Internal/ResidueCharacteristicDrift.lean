module

public import LaguerreGeneral.Internal.WeightedCharacteristicDrift
public import LaguerreGeneral.Internal.ResidueCharacteristicCovariance
import Mathlib.Tactic

public section

open scoped BigOperators
open Polynomial

namespace LaguerreGeneral.Internal

/-- The actual residue characteristic identity intertwines the shifted B2 drift
up to the explicit tangent weight-pair correction. Lower collisions are excluded
because this statement uses the literal rational lower source operator. -/
lemma residue_characteristic_drift_one (n : ℕ) (θ z : ℝ) (x : Fin (n + 1) → ℝ)
    (hx : StrictMono x) (y : Fin n → ℝ) (hy : Function.Injective y) :
    b2Expr (n + 1) θ (fun t => Polynomial.eval z
        (weightedNodalPolynomial (n + 1) t (residueWeightExpr n x y))) x -
      b2Expr n θ (fun t => Polynomial.eval z (Lagrange.nodal Finset.univ t)) y -
      θ * b1Expr (n + 1) (fun t => Polynomial.eval z
        (weightedNodalPolynomial (n + 1) t (residueWeightExpr n x y))) x =
      θ * ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (residueWeightExpr n x y i - residueWeightExpr n x y j) *
          (x i + x j) / (x i - x j) *
            Polynomial.eval z (Lagrange.nodal ((Finset.univ.erase i).erase j) x) := by
  have h := b2Expr_weightedNodal_shift n θ z x (residueWeightExpr n x y) hx.injective
  rw [weightedNodalPolynomial_residue n x hx y] at h
  rw [b2Expr_nodal_univ n θ z y hy]
  linear_combination h

lemma residue_characteristic_drift_two (n : ℕ) (θ z : ℝ) (x : Fin (n + 1) → ℝ)
    (hx : StrictMono x) (y : Fin n → ℝ) (hy : Function.Injective y) :
    jackDifferentialExpr (n + 1) θ (fun t => Polynomial.eval z
        (weightedNodalPolynomial (n + 1) t (residueWeightExpr n x y))) x -
      jackDifferentialExpr n θ (fun t => Polynomial.eval z (Lagrange.nodal Finset.univ t)) y -
      2 * θ * b3Expr (n + 1) (fun t => Polynomial.eval z
        (weightedNodalPolynomial (n + 1) t (residueWeightExpr n x y))) x =
      2 * θ * ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (residueWeightExpr n x y i - residueWeightExpr n x y j) *
          (x i * x j) / (x i - x j) *
            Polynomial.eval z (Lagrange.nodal ((Finset.univ.erase i).erase j) x) := by
  have h := jackDifferentialExpr_weightedNodal_shift n θ z x (residueWeightExpr n x y) hx.injective
  rw [weightedNodalPolynomial_residue n x hx y] at h
  rw [jackDifferentialExpr_nodal_univ n θ z y hy]
  linear_combination h

end LaguerreGeneral.Internal
