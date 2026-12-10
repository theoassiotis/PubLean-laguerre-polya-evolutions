module

public import LaguerreEvolution.Internal.SecondOrderTaylorMesh
public import LaguerreEvolution.Internal.BrownianQuadraticVariation
import Mathlib.Tactic

/-! A pathwise Taylor remainder limit from a produced finite quadratic-sum limit.
This deterministic lemma does not assume or assert a stochastic Itô identity. -/

public section

open Set Filter
open scoped NNReal BigOperators Topology

namespace LaguerreGeneral.Internal

lemma uniformPathIncrements_eventually_small {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (ω : Ω) (hc : Continuous (fun t => B t ω)) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ i < n + 1,
      dist (B (uniformItoTime T n i) ω) (B (uniformItoTime T n (i + 1)) ω) < δ := by
  obtain ⟨η, hη, hm⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).uniformContinuousOn_of_continuous hc.continuousOn) δ hδ
  have hw : Tendsto (fun n : ℕ => (T : ℝ) / (n + 1)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  filter_upwards [hw.eventually (gt_mem_nhds hη)] with n hn
  intro i hi
  apply hm (uniformItoTime T n i) ⟨bot_le, uniformItoTime_le T n i hi.le⟩
    (uniformItoTime T n (i + 1)) ⟨bot_le, uniformItoTime_le T n (i + 1) (Nat.succ_le_of_lt hi)⟩
  rw [NNReal.dist_eq, uniformItoTime_next]
  rw [show (uniformItoTime T n i : ℝ) - ((uniformItoTime T n i : ℝ) + (T : ℝ) / (n + 1)) =
    -((T : ℝ) / (n + 1)) by ring, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (T : ℝ) / (n + 1))]
  exact hn

lemma taylor_uniform_mesh_eventually_bound {Ω : Type*} (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) (hc : Continuous (fun t => B t ω))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      ‖secondOrderTaylorSum f (fun i => B (uniformItoTime T n i) ω) (n + 1)‖ ≤
        ε * brownianQuadraticSum B (uniformItoTime T n) (n + 1) ω := by
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨δ, hδ, hb⟩ := secondOrderTaylorSum_uniform_bound f hf (-C) C ε hε
  filter_upwards [uniformPathIncrements_eventually_small B T ω hc δ hδ] with n hn
  apply hb (fun i => B (uniformItoTime T n i) ω) (n + 1) _ hn
  intro i hi
  exact abs_le.mp (by simpa only [Real.norm_eq_abs] using
    (hC (uniformItoTime T n i) ⟨bot_le, uniformItoTime_le T n i hi⟩))

lemma taylor_uniform_mesh_tendsto_of_quadratic_tendsto {Ω : Type*}
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω)
    (hc : Continuous (fun t => B t ω)) (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (q : ℝ) (hq : Tendsto (fun n => brownianQuadraticSum B (uniformItoTime T (φ n)) (φ n + 1) ω)
      atTop (nhds q)) :
    Tendsto (fun n => secondOrderTaylorSum f (fun i => B (uniformItoTime T (φ n) i) ω) (φ n + 1))
      atTop (nhds 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let M : ℝ := |q| + 1
  have hM : 0 < M := by dsimp only [M]; positivity
  have hqM : q < M := by dsimp only [M]; linarith only [le_abs_self q]
  have hr := hφ.eventually
    (taylor_uniform_mesh_eventually_bound f hf B T ω hc (ε / (2 * M)) (by positivity))
  filter_upwards [hr, hq.eventually (gt_mem_nhds hqM)] with n hn hqn
  rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
  calc
    _ ≤ ε / (2 * M) * brownianQuadraticSum B (uniformItoTime T (φ n)) (φ n + 1) ω := hn
    _ ≤ ε / (2 * M) * M := mul_le_mul_of_nonneg_left hqn.le (by positivity)
    _ = ε / 2 := by field_simp
    _ < ε := by linarith only [hε]

end LaguerreGeneral.Internal
