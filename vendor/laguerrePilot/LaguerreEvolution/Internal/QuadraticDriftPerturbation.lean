module

public import LaguerreEvolution.Internal.DriftPrimitiveMesh
import Mathlib.Tactic

/-! Finite weighted quadratic sums are stable under a perturbation with
vanishing squared increments. The actual drift application supplies this limit. -/

public section

open Set Filter
open scoped NNReal BigOperators Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma finite_weighted_quadratic_perturbation_bound (a m w : ℕ → ℝ) (N : ℕ)
    (C : ℝ≥0) (hw : ∀ i < N, |w i| ≤ (C : ℝ)) :
    |∑ i ∈ Finset.range N, w i * ((a i + m i) ^ 2 - m i ^ 2)| ≤ (C : ℝ) *
      ((∑ i ∈ Finset.range N, a i ^ 2) +
        2 * Real.sqrt (∑ i ∈ Finset.range N, a i ^ 2) * Real.sqrt (∑ i ∈ Finset.range N, m i ^ 2)) := by
  have hCS : (∑ i ∈ Finset.range N, |a i * m i|) ≤
      Real.sqrt (∑ i ∈ Finset.range N, a i ^ 2) * Real.sqrt (∑ i ∈ Finset.range N, m i ^ 2) := by
    simpa only [Real.sqrt_sq_eq_abs, ← abs_mul] using Real.sum_sqrt_mul_sqrt_le (Finset.range N)
      (fun i => sq_nonneg (a i)) (fun i => sq_nonneg (m i))
  calc
    _ ≤ ∑ i ∈ Finset.range N, |w i * ((a i + m i) ^ 2 - m i ^ 2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range N, (C : ℝ) * (a i ^ 2 + 2 * |a i * m i|) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      have hid : (a i + m i) ^ 2 - m i ^ 2 = a i ^ 2 + 2 * (a i * m i) := by ring
      have hb : |(a i + m i) ^ 2 - m i ^ 2| ≤ a i ^ 2 + 2 * |a i * m i| := by
        rw [hid]
        calc
          _ ≤ |a i ^ 2| + |2 * (a i * m i)| := abs_add_le _ _
          _ = _ := by
            rw [abs_of_nonneg (sq_nonneg (a i)), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul (hw i (Finset.mem_range.mp hi)) hb (abs_nonneg _) C.coe_nonneg
    _ = (C : ℝ) * ((∑ i ∈ Finset.range N, a i ^ 2) +
        2 * ∑ i ∈ Finset.range N, |a i * m i|) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith only [hCS]) C.coe_nonneg

lemma weighted_quadratic_perturbation_tendsto (a m w : ℕ → ℕ → ℝ) (N : ℕ → ℕ)
    (C : ℝ≥0) (hw : ∀ n i, i < N n → |w n i| ≤ (C : ℝ))
    (ha : Tendsto (fun n => ∑ i ∈ Finset.range (N n), a n i ^ 2) atTop (nhds 0))
    (q : ℝ) (hm : Tendsto (fun n => ∑ i ∈ Finset.range (N n), m n i ^ 2) atTop (nhds q)) :
    Tendsto (fun n => ∑ i ∈ Finset.range (N n), w n i * ((a n i + m n i) ^ 2 - m n i ^ 2))
      atTop (nhds 0) := by
  apply squeeze_zero_norm (fun n => finite_weighted_quadratic_perturbation_bound
    (a n) (m n) (w n) (N n) C (hw n))
  have h := (ha.add ((((Real.continuous_sqrt.tendsto 0).comp ha).const_mul 2).mul
    ((Real.continuous_sqrt.tendsto q).comp hm))).const_mul (C : ℝ)
  simpa only [Real.sqrt_zero, mul_zero, zero_mul, add_zero, Function.comp_def] using h

lemma quadratic_perturbation_tendsto (a m : ℕ → ℕ → ℝ) (N : ℕ → ℕ)
    (ha : Tendsto (fun n => ∑ i ∈ Finset.range (N n), a n i ^ 2) atTop (nhds 0))
    (q : ℝ) (hm : Tendsto (fun n => ∑ i ∈ Finset.range (N n), m n i ^ 2) atTop (nhds q)) :
    Tendsto (fun n => ∑ i ∈ Finset.range (N n), (a n i + m n i) ^ 2) atTop (nhds q) := by
  have he := weighted_quadratic_perturbation_tendsto a m (fun _ _ => 1) N 1
    (fun _ _ _ => by simp only [abs_one, NNReal.coe_one, le_rfl]) ha q hm
  have hid (n) : (∑ i ∈ Finset.range (N n), (1 : ℝ) * ((a n i + m n i) ^ 2 - m n i ^ 2)) +
      (∑ i ∈ Finset.range (N n), m n i ^ 2) =
      ∑ i ∈ Finset.range (N n), (a n i + m n i) ^ 2 := by
    simp only [one_mul, Finset.sum_sub_distrib, sub_add_cancel]
  simpa only [hid, zero_add] using he.add hm

end LaguerreGeneral.Internal
