module

public import LaguerreEvolution.Internal.JacobiWeightedTraceAlgebra
import Mathlib.Tactic

/-! Exact first-cluster cancellation and finite external-interaction bounds.
The dimensions are split as `r + k`: the first `r` coordinates form the
cluster and the final `k` coordinates are external. No occupation or stochastic
limit statement is asserted. -/

public section

open Set
open scoped BigOperators

namespace LaguerreGeneral.Internal

lemma jacobiItoDrift_first_cluster_row (r k : ℕ) (a b θ : ℝ)
    (x : Fin (r + k) → ℝ) (i : Fin r) :
    jacobiItoDrift (r + k) a b θ x (Fin.castAdd k i) =
      jacobiItoDrift r a b θ (fun j => x (Fin.castAdd k j)) i +
        2 * θ * ∑ j : Fin k,
          2 * x (Fin.castAdd k i) * (1 - x (Fin.castAdd k i)) /
            (x (Fin.castAdd k i) - x (Fin.natAdd r j)) := by
  have hbig : (∑ j ∈ Finset.univ.erase (Fin.castAdd k i),
      2 * x (Fin.castAdd k i) * (1 - x (Fin.castAdd k i)) / (x (Fin.castAdd k i) - x j)) =
      ∑ j : Fin (r + k),
        2 * x (Fin.castAdd k i) * (1 - x (Fin.castAdd k i)) / (x (Fin.castAdd k i) - x j) :=
    Finset.sum_erase Finset.univ (by simp)
  have hsmall : (∑ j ∈ Finset.univ.erase i,
      2 * x (Fin.castAdd k i) * (1 - x (Fin.castAdd k i)) /
        (x (Fin.castAdd k i) - x (Fin.castAdd k j))) =
      ∑ j : Fin r, 2 * x (Fin.castAdd k i) * (1 - x (Fin.castAdd k i)) /
        (x (Fin.castAdd k i) - x (Fin.castAdd k j)) :=
    Finset.sum_erase Finset.univ (by simp)
  unfold jacobiItoDrift
  rw [hbig, hsmall, Fin.sum_univ_add]
  ring

lemma jacobiItoDrift_first_cluster_sum (r k : ℕ) (a b θ : ℝ)
    (x : Fin (r + k) → ℝ) (hx : Function.Injective x) :
    (∑ i : Fin r, jacobiItoDrift (r + k) a b θ x (Fin.castAdd k i)) =
      2 * θ * ((r : ℝ) * (a + (r : ℝ) - 1) -
        (a + b + 2 * ((r : ℝ) - 1)) * (∑ i : Fin r, x (Fin.castAdd k i)) +
          ∑ i : Fin r, ∑ j : Fin k,
            2 * x (Fin.castAdd k i) * (1 - x (Fin.castAdd k i)) /
              (x (Fin.castAdd k i) - x (Fin.natAdd r j))) := by
  simp_rw [jacobiItoDrift_first_cluster_row]
  have hxr : Function.Injective (fun j : Fin r => x (Fin.castAdd k j)) := by
    intro i j hij
    exact Fin.castAdd_injective r k (hx hij)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    jacobiItoDrift_sum r a b θ (fun j => x (Fin.castAdd k j)) hxr]
  ring

lemma jacobi_cluster_inward_constant_pos (r : ℕ) (hr : 2 ≤ r) (a θ : ℝ)
    (ha : 0 ≤ a) (hθ : (1 / 2 : ℝ) ≤ θ) :
    0 < 2 * θ * (r : ℝ) * (a + (r : ℝ) - 1) := by
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hθpos : 0 < θ := by linarith
  have hrpos : (0 : ℝ) < r := by linarith
  have hapos : 0 < a + (r : ℝ) - 1 := by linarith
  positivity

lemma jacobi_cluster_external_interaction_bound (u v δ : ℝ)
    (hu : u ∈ Icc (0 : ℝ) 1) (hv : δ ≤ v) (hδ : 0 < δ) (huδ : u ≤ δ / 2) :
    -(4 / δ) * u ≤ 2 * u * (1 - u) / (u - v) ∧
      2 * u * (1 - u) / (u - v) ≤ 0 := by
  have hgap : 0 < v - u := by linarith
  have hden : δ / 2 ≤ v - u := by linarith
  have hq : 0 ≤ 2 * u * (1 - u) :=
    mul_nonneg (mul_nonneg (by norm_num) hu.1) (sub_nonneg.mpr hu.2)
  have hqle : 2 * u * (1 - u) ≤ 2 * u := by nlinarith [sq_nonneg u]
  have hr : 2 * u * (1 - u) / (v - u) ≤ (4 / δ) * u := by
    apply (div_le_iff₀ hgap).2
    have hc : 0 ≤ 4 / δ := by positivity
    have hh := mul_le_mul_of_nonneg_left hden (mul_nonneg hc hu.1)
    have hid : (4 / δ) * u * (δ / 2) = 2 * u := by field_simp; ring
    rw [hid] at hh
    exact hqle.trans hh
  have hid : 2 * u * (1 - u) / (u - v) = -(2 * u * (1 - u) / (v - u)) := by
    rw [← neg_sub v u, div_neg]
  rw [hid]
  constructor
  · linarith only [hr]
  · exact neg_nonpos.mpr (div_nonneg hq hgap.le)

end LaguerreGeneral.Internal
