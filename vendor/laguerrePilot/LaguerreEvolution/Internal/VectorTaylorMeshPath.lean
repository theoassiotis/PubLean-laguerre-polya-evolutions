module

public import LaguerreEvolution.Internal.FiniteVectorTaylor
public import LaguerreEvolution.Internal.TaylorMeshPathLimit
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-! Pathwise finite-dimensional Taylor remainders. Quadratic convergence is an
explicit deterministic input here, not a substitute for a stochastic producer. -/

public section

open Set Filter
open scoped NNReal BigOperators Topology

namespace LaguerreGeneral.Internal

lemma uniform_vector_path_increments_small {Ω E : Type*} [PseudoMetricSpace E]
    (X : ℝ≥0 → Ω → E) (T : ℝ≥0) (ω : Ω) (hc : Continuous (fun t => X t ω))
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ i < n + 1,
      dist (X (uniformItoTime T n i) ω) (X (uniformItoTime T n (i + 1)) ω) < δ := by
  obtain ⟨η, hη, hm⟩ := (Metric.uniformContinuousOn_iff (f := fun t => X t ω)).mp
    ((isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).uniformContinuousOn_of_continuous hc.continuousOn) δ hδ
  have hw : Tendsto (fun n : ℕ => (T : ℝ) / (n + 1)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  filter_upwards [hw.eventually (gt_mem_nhds hη)] with n hn
  intro i hi
  apply hm (uniformItoTime T n i) ⟨bot_le, uniformItoTime_le T n i hi.le⟩
    (uniformItoTime T n (i + 1)) ⟨bot_le, uniformItoTime_le T n (i + 1) (Nat.succ_le_of_lt hi)⟩
  rw [NNReal.dist_eq, uniformItoTime_next]
  rw [show (uniformItoTime T n i : ℝ) - ((uniformItoTime T n i : ℝ) + (T : ℝ) / (n + 1)) =
    -((T : ℝ) / (n + 1)) by ring, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ (T : ℝ) / (n + 1))]
  exact hn

lemma vector_taylor_uniform_mesh_eventually_bound {Ω ι : Type*} [Fintype ι]
    (f : (ι → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (X : ℝ≥0 → Ω → ι → ℝ)
    (T : ℝ≥0) (ω : Ω) (hc : Continuous (fun t => X t ω)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      ‖vectorTaylorSum f (fun k => X (uniformItoTime T n k) ω) (n + 1)‖ ≤
        ε * ∑ k ∈ Finset.range (n + 1), ∑ i,
          (X (uniformItoTime T n (k + 1)) ω i - X (uniformItoTime T n k) ω i) ^ 2 := by
  classical
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨δ, hδ, hb⟩ := finite_vector_taylor_uniform_bound f hf (Metric.closedBall 0 C)
    (isCompact_closedBall _ _) (convex_closedBall _ _) ε hε
  filter_upwards [uniform_vector_path_increments_small X T ω hc δ hδ] with n hn
  apply hb (fun k => X (uniformItoTime T n k) ω) (n + 1) _ hn
  intro k hk
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hC _ ⟨bot_le, uniformItoTime_le T n k hk⟩

lemma vector_taylor_uniform_mesh_tendsto_of_quadratic_tendsto {Ω ι : Type*} [Fintype ι]
    (f : (ι → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (X : ℝ≥0 → Ω → ι → ℝ)
    (T : ℝ≥0) (ω : Ω) (hc : Continuous (fun t => X t ω))
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) (q : ℝ)
    (hq : Tendsto (fun n => ∑ k ∈ Finset.range (φ n + 1), ∑ i,
      (X (uniformItoTime T (φ n) (k + 1)) ω i - X (uniformItoTime T (φ n) k) ω i) ^ 2)
      atTop (nhds q)) :
    Tendsto (fun n => vectorTaylorSum f (fun k => X (uniformItoTime T (φ n) k) ω) (φ n + 1))
      atTop (nhds 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let M : ℝ := |q| + 1
  have hM : 0 < M := by dsimp only [M]; positivity
  have hqM : q < M := by dsimp only [M]; linarith only [le_abs_self q]
  have hr := hφ.eventually
    (vector_taylor_uniform_mesh_eventually_bound f hf X T ω hc (ε / (2 * M)) (by positivity))
  filter_upwards [hr, hq.eventually (gt_mem_nhds hqM)] with n hn hqn
  rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
  calc
    _ ≤ ε / (2 * M) * _ := hn
    _ ≤ ε / (2 * M) * M := mul_le_mul_of_nonneg_left hqn.le (by positivity)
    _ = ε / 2 := by field_simp
    _ < ε := by linarith only [hε]

end LaguerreGeneral.Internal
