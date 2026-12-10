module

public import LaguerreEvolution.Internal.ContinuousProcessLimits
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal BigOperators

namespace LaguerreGeneral.Internal

/-- Uniform convergence from eventually summable successive differences; no continuity
of the approximants is required. -/
lemma brownian_step_uniform_limsup {α : Type*} (f : ℕ → α → ℝ)
    (a : ℕ → ℝ) (ha : Summable a) (s : Set α)
    (hb : ∀ᶠ n in atTop, ∀ t ∈ s, ‖f (n+1) t - f n t‖ ≤ a n) :
    TendstoUniformlyOn f (fun t => limsup (fun n => f n t) atTop) atTop s := by
  let D : ℕ → α → ℝ := fun n t => f (n+1) t - f n t
  have huni := tendstoUniformlyOn_tsum_nat_eventually (f := D) ha hb
  have hconv (t) (ht : t ∈ s) :
      Tendsto (fun n => f n t) atTop (nhds (f 0 t + ∑' n, D n t)) := by
    have h := (huni.tendsto_at ht).const_add (f 0 t)
    exact h.congr' (Eventually.of_forall fun N => by
      rw [show (∑ n ∈ Finset.range N, D n t) = f N t - f 0 t from
        Finset.sum_range_sub (fun n => f n t) N]
      ring)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp huni ε hε] with n hn t ht
  rw [(hconv t ht).limsup_eq]
  have htel : (∑ k ∈ Finset.range n, D k t) = f n t - f 0 t :=
    Finset.sum_range_sub (fun k => f k t) n
  have hh := hn t ht
  rw [htel] at hh
  simpa only [Real.dist_eq, show f 0 t + ∑' k, D k t - f n t =
    (∑' k, D k t) - (f n t - f 0 t) by ring] using hh

/-- A uniform limit of step functions is continuous when their local jumps tend to zero. -/
lemma brownian_continuous_of_uniform_limit_vanishing_jumps {α : Type*} [PseudoMetricSpace α]
    (f : ℕ → α → ℝ) (F : α → ℝ) (a : ℕ → ℝ)
    (hF : TendstoUniformly f F atTop) (ha : Tendsto a atTop (nhds 0))
    (hjump : ∀ᶠ n in atTop, ∃ δ > 0,
      ∀ s t, dist s t < δ → dist (f n s) (f n t) ≤ a n) : Continuous F := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  have hj := hjump.and ((Metric.tendstoUniformly_iff.mp hF) (ε / 3) hε3)
  have hj := hj.and (ha.eventually (gt_mem_nhds hε3))
  obtain ⟨n, ⟨⟨δ, hδ, hosc⟩, happrox⟩, hsmall⟩ := hj.exists
  refine ⟨δ, hδ, fun s hs => ?_⟩
  have h1 := happrox s
  have h2 := happrox t
  have h3 := hosc s t hs
  calc
    dist (F s) (F t) ≤ dist (F s) (f n s) + dist (f n s) (f n t) +
      dist (f n t) (F t) := dist_triangle4 _ _ _ _
    _ < ε := by rw [dist_comm (f n t) (F t)]; linarith

end LaguerreGeneral.Internal
