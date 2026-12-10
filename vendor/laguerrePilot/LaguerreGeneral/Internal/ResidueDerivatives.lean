module

public import LaguerreGeneral.Internal.ResidueChart
import Mathlib.Tactic

public section

open scoped BigOperators
open Polynomial Finset

namespace LaguerreGeneral.Internal

/-- The exact coordinate-update formula separates the one differentiated root. -/
lemma residueWeightExpr_update (n : ℕ) (x : Fin (n + 1) → ℝ) (y : Fin n → ℝ)
    (j : Fin (n + 1)) (i : Fin n) (t : ℝ) :
    residueWeightExpr n x (Function.update y i t) j =
      (x j - t) * (∏ k ∈ Finset.univ.erase i, (x j - y k)) /
        nodeDenominatorExpr n x j := by
  rw [residueWeightExpr_eq_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  rw [Function.update_self]
  have hp : (∏ k ∈ Finset.univ.erase i, (x j - Function.update y i t k)) =
      ∏ k ∈ Finset.univ.erase i, (x j - y k) := by
    apply Finset.prod_congr rfl
    intro k hk
    rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  rw [hp]
  rfl

/-- Partial derivatives are polynomial expressions divided only by fixed nodal constants. -/
lemma partial_residueWeightExpr (n : ℕ) (x : Fin (n + 1) → ℝ) (y : Fin n → ℝ)
    (j : Fin (n + 1)) (i : Fin n) :
    partialExpr n i (fun z => residueWeightExpr n x z j) y =
      -(∏ k ∈ Finset.univ.erase i, (x j - y k)) / nodeDenominatorExpr n x j := by
  unfold partialExpr
  have hf : (fun t => residueWeightExpr n x (Function.update y i t) j) =
      fun t => (x j - t) * (∏ k ∈ Finset.univ.erase i, (x j - y k)) /
        nodeDenominatorExpr n x j := by
    funext t
    exact residueWeightExpr_update n x y j i t
  rw [hf]
  have h := ((((hasDerivAt_id' (y i)).const_sub (x j)).mul_const
    (∏ k ∈ Finset.univ.erase i, (x j - y k))).div_const (nodeDenominatorExpr n x j)).deriv
  simpa only [neg_one_mul] using h

lemma strict_cross_distance_ne_zero (n : ℕ) (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (y : Fin n → ℝ) (hy : y ∈ strictInterlacingSet n x)
    (j : Fin (n + 1)) (i : Fin n) : x j - y i ≠ 0 := by
  by_cases hji : j ≤ i.castSucc
  · exact (sub_neg.mpr ((hx.monotone hji).trans_lt (hy i).1)).ne
  · have hij : i.succ ≤ j := Fin.castSucc_lt_iff_succ_le.mp (lt_of_not_ge hji)
    exact (sub_pos.mpr ((hy i).2.trans_le (hx.monotone hij))).ne'

/-- Cauchy-matrix form of the Jacobian entries in the strict chamber. -/
lemma partial_residueWeightExpr_cauchy (n : ℕ) (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (y : Fin n → ℝ) (hy : y ∈ strictInterlacingSet n x)
    (j : Fin (n + 1)) (i : Fin n) :
    partialExpr n i (fun z => residueWeightExpr n x z j) y =
      -residueWeightExpr n x y j / (x j - y i) := by
  rw [partial_residueWeightExpr, residueWeightExpr_eq_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  change -(∏ k ∈ Finset.univ.erase i, (x j - y k)) / nodeDenominatorExpr n x j =
    -(((x j - y i) * ∏ k ∈ Finset.univ.erase i, (x j - y k)) /
      nodeDenominatorExpr n x j) / (x j - y i)
  field_simp [nodeDenominatorExpr_ne_zero n x hx j,
    strict_cross_distance_ne_zero n x hx y hy j i]

/-- Exact partial Jacobian entries for the n-dimensional simplex chart. -/
lemma partial_residueChart (n : ℕ) (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (y : Fin n → ℝ) (hy : y ∈ strictInterlacingSet n x) (j i : Fin n) :
    partialExpr n i (fun z => residueChart n x z j) y =
      -residueWeightExpr n x y j.castSucc / (x j.castSucc - y i) :=
  partial_residueWeightExpr_cauchy n x hx y hy j.castSucc i

/-- The finite-dimensional chart is differentiable on the whole ambient space. -/
lemma differentiable_residueChart (n : ℕ) (x : Fin (n + 1) → ℝ) :
    Differentiable ℝ (residueChart n x) := by
  unfold residueChart
  apply differentiable_pi.mpr
  intro j
  simp_rw [residueWeightExpr_eq_prod]
  fun_prop

end LaguerreGeneral.Internal
