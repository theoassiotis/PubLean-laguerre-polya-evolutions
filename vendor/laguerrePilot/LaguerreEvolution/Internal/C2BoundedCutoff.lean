module

public import LaguerreEvolution.Internal.SecondOrderTaylorMesh
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Tactic

/-! Actual compactly supported C² cutoffs agreeing with the value and first two
jets on any prescribed compact interval. -/

public section

open Set Filter
open scoped NNReal Topology

namespace LaguerreGeneral.Internal

set_option backward.isDefEq.respectTransparency false in
lemma continuous_compactSupport_real_bound (g : ℝ → ℝ) (hg : Continuous g)
    (hs : HasCompactSupport g) : ∃ C : ℝ≥0, ∀ x, ‖g x‖ ≤ (C : ℝ) := by
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨⟨max C 0, le_max_right _ _⟩, ?_⟩
  intro x
  change ‖g x‖ ≤ max C 0
  by_cases hx : x ∈ tsupport g
  · exact (hC x hx).trans (le_max_left _ _)
  · simpa only [image_eq_zero_of_notMem_tsupport hx, norm_zero] using le_max_right C 0

set_option backward.isDefEq.respectTransparency false in
lemma exists_C2_bounded_cutoff (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (R : ℝ≥0) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ HasCompactSupport g ∧
      (∃ C₁ C₂ : ℝ≥0, (∀ x, ‖deriv g x‖ ≤ (C₁ : ℝ)) ∧
        ∀ x, ‖iteratedDeriv 2 g x‖ ≤ (C₂ : ℝ)) ∧
      ∀ x, ‖x‖ ≤ (R : ℝ) → g x = f x ∧ deriv g x = deriv f x ∧
        iteratedDeriv 2 g x = iteratedDeriv 2 f x := by
  let b : ContDiffBump (0 : ℝ) := ⟨(R : ℝ) + 1, (R : ℝ) + 2, by positivity, by linarith⟩
  let g : ℝ → ℝ := fun x => b x * f x
  have hgc : ContDiff ℝ 2 g := b.contDiff.mul hf
  have hgs : HasCompactSupport g := b.hasCompactSupport.mul_right
  have hd : Continuous (deriv g) := by
    simpa only [iteratedDeriv_one] using hgc.continuous_iteratedDeriv 1 (by norm_num)
  obtain ⟨C₁, hC₁⟩ := continuous_compactSupport_real_bound (deriv g) hd hgs.deriv
  have htwo (u : ℝ → ℝ) : iteratedDeriv 2 u = deriv (deriv u) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have h₂s : HasCompactSupport (iteratedDeriv 2 g) := by
    rw [htwo]
    exact hgs.deriv.deriv
  obtain ⟨C₂, hC₂⟩ := continuous_compactSupport_real_bound (iteratedDeriv 2 g)
    (hgc.continuous_iteratedDeriv' 2) h₂s
  refine ⟨g, hgc, hgs, ⟨C₁, C₂, hC₁, hC₂⟩, ?_⟩
  intro x hx
  have hxb : x ∈ Metric.ball (0 : ℝ) b.rIn := by
    rw [Metric.mem_ball, dist_zero_right]
    change ‖x‖ < (R : ℝ) + 1
    linarith only [hx]
  have heq : g =ᶠ[nhds x] f := by
    filter_upwards [b.eventuallyEq_one_of_mem_ball hxb] with y hy
    change b y * f y = f y
    change b y = (1 : ℝ) at hy
    rw [hy, one_mul]
  refine ⟨heq.self_of_nhds, heq.deriv_eq, ?_⟩
  rw [htwo, htwo]
  exact heq.deriv.deriv_eq

end LaguerreGeneral.Internal
