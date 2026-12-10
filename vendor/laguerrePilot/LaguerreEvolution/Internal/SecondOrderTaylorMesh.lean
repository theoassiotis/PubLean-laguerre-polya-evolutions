module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.MetricSpace.Pseudo.Real
import Mathlib.Tactic

/-! Uniform second-order Taylor remainders and exact finite-mesh decompositions. -/

@[expose] public section

open Set
open scoped BigOperators

namespace LaguerreGeneral.Internal

noncomputable def secondOrderTaylorRemainder (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  f y - f x - deriv f x * (y - x) - iteratedDeriv 2 f x / 2 * (y - x) ^ 2

noncomputable def secondOrderTaylorSum (f : ℝ → ℝ) (u : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, secondOrderTaylorRemainder f (u i) (u (i + 1))

lemma taylor_second_order_mean (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (x y : ℝ) (hxy : x ≠ y) :
    ∃ z ∈ uIoo x y, f y - f x - deriv f x * (y - x) =
      iteratedDeriv 2 f z / 2 * (y - x) ^ 2 := by
  obtain ⟨z, hz, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hxy hf.contDiffOn
  have hd : derivWithin f (uIcc x y) x = deriv f x :=
    (hf.differentiable (by norm_num)).differentiableAt.derivWithin
      ((uniqueDiffOn_uIcc hxy) x left_mem_uIcc)
  have hp : taylorWithinEval f 1 (uIcc x y) x y = f x + deriv f x * (y - x) := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, taylorWithinEval_succ, taylor_within_zero_eval,
      iteratedDerivWithin_one, hd]
    norm_num
    ring
  rw [hp] at he
  refine ⟨z, hz, ?_⟩
  norm_num at he
  linarith only [he]

lemma secondOrderTaylorRemainder_self (f : ℝ → ℝ) (x : ℝ) :
    secondOrderTaylorRemainder f x x = 0 := by
  simp only [secondOrderTaylorRemainder, sub_self, mul_zero, zero_pow (by decide : 2 ≠ 0)]

lemma secondOrderTaylorRemainder_uniform (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (a b : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, dist x y < δ →
      ‖secondOrderTaylorRemainder f x y‖ ≤ ε * (y - x) ^ 2 := by
  have hg : Continuous (iteratedDeriv 2 f) := hf.continuous_iteratedDeriv' 2
  obtain ⟨δ, hδ, hm⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn) (2 * ε) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro x hx y hy hdist
  by_cases heq : x = y
  · subst y
    simp only [secondOrderTaylorRemainder_self, norm_zero, sub_self,
      zero_pow (by decide : 2 ≠ 0), mul_zero, le_rfl]
  obtain ⟨z, hz, hmean⟩ := taylor_second_order_mean f hf x y heq
  have hzu : z ∈ uIcc x y := uIoo_subset_uIcc_self hz
  have hzi : z ∈ Icc a b := uIcc_subset_Icc hx hy hzu
  have hzx : dist z x < δ := (Real.dist_le_of_mem_uIcc hzu left_mem_uIcc).trans_lt hdist
  have hmod : |iteratedDeriv 2 f z - iteratedDeriv 2 f x| < 2 * ε := by
    simpa only [Real.dist_eq] using hm z hzi x hx hzx
  have he : secondOrderTaylorRemainder f x y =
      (iteratedDeriv 2 f z - iteratedDeriv 2 f x) / 2 * (y - x) ^ 2 := by
    change (f y - f x - deriv f x * (y - x)) - iteratedDeriv 2 f x / 2 * (y - x) ^ 2 = _
    rw [hmean]
    ring
  rw [he, norm_mul, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (y - x))]
  exact mul_le_mul_of_nonneg_right (by linarith only [hmod]) (sq_nonneg _)

lemma secondOrderTaylorSum_mesh_identity (f : ℝ → ℝ) (u : ℕ → ℝ) (N : ℕ) :
    f (u N) - f (u 0) =
      (∑ i ∈ Finset.range N, deriv f (u i) * (u (i + 1) - u i)) +
        (1 / 2 : ℝ) * (∑ i ∈ Finset.range N, iteratedDeriv 2 f (u i) * (u (i + 1) - u i) ^ 2) +
          secondOrderTaylorSum f u N := by
  rw [← Finset.sum_range_sub (fun i => f (u i)) N]
  simp only [secondOrderTaylorSum, secondOrderTaylorRemainder, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma secondOrderTaylorSum_uniform_bound (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (a b : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (u : ℕ → ℝ) (N : ℕ), (∀ i ≤ N, u i ∈ Icc a b) →
      (∀ i < N, dist (u i) (u (i + 1)) < δ) →
        ‖secondOrderTaylorSum f u N‖ ≤ ε * ∑ i ∈ Finset.range N, (u (i + 1) - u i) ^ 2 := by
  obtain ⟨δ, hδ, hb⟩ := secondOrderTaylorRemainder_uniform f hf a b ε hε
  refine ⟨δ, hδ, ?_⟩
  intro u N hu hd
  calc
    _ ≤ ∑ i ∈ Finset.range N, ‖secondOrderTaylorRemainder f (u i) (u (i + 1))‖ := norm_sum_le ..
    _ ≤ ∑ i ∈ Finset.range N, ε * (u (i + 1) - u i) ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      have hin := Finset.mem_range.mp hi
      exact hb (u i) (hu i hin.le) (u (i + 1)) (hu (i + 1) (Nat.succ_le_of_lt hin)) (hd i hin)
    _ = _ := (Finset.mul_sum ..).symm

end LaguerreGeneral.Internal
