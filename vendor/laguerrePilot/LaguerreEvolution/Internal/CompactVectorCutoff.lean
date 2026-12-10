module

public import LaguerreEvolution.Internal.CompactVectorBounds
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic

/-! Compact C² vector cutoffs with exact first and second jets on any ball. -/
@[expose] public section
open Set Filter
open scoped NNReal Topology
namespace LaguerreGeneral.Internal

lemma compactSupport_continuous_bound {E F : Type*} [TopologicalSpace E]
    [NormedAddCommGroup F] (g : E → F) (hg : Continuous g)
    (hs : HasCompactSupport g) : ∃ C : ℝ≥0, ∀ x, ‖g x‖ ≤ (C : ℝ) := by
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨⟨max C 0, le_max_right _ _⟩,fun x => ?_⟩
  change ‖g x‖ ≤ max C 0
  by_cases hx : x ∈ tsupport g
  · exact (hC x hx).trans (le_max_left _ _)
  · simpa only [image_eq_zero_of_notMem_tsupport hx,norm_zero] using le_max_right C 0

set_option backward.isDefEq.respectTransparency false in
lemma compactSupport_vector_derivative_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → ℝ) → ℝ) (hgc : ContDiff ℝ 2 g) (hgs : HasCompactSupport g) :
    ∃ C₁ C₂ : ℝ≥0, (∀ x i, ‖vectorPartial g i x‖ ≤ (C₁ : ℝ)) ∧
      ∀ x i j, ‖vectorSecondPartial g i j x‖ ≤ (C₂ : ℝ) := by
  classical
  obtain ⟨C₁,C₂,h₁,h₂⟩ := compact_vector_derivative_bounds g hgc (tsupport g) hgs
  refine ⟨C₁,C₂,?_,?_⟩
  · intro x i
    by_cases hx : x ∈ tsupport g
    · exact h₁ x hx i
    · simp only [vectorPartial,fderiv_of_notMem_tsupport ℝ hx,zero_apply,norm_zero]
      exact C₁.coe_nonneg
  · intro x i j
    by_cases hx : x ∈ tsupport g
    · exact h₂ x hx i j
    · have hxd : x ∉ tsupport (fderiv ℝ g) := fun h => hx (tsupport_fderiv_subset ℝ h)
      simp only [vectorSecondPartial,fderiv_of_notMem_tsupport ℝ hxd,
        zero_apply,norm_zero]
      exact C₂.coe_nonneg

set_option backward.isDefEq.respectTransparency false in
lemma exists_C2_vector_bounded_cutoff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (R : ℝ≥0) :
    ∃ g : (ι → ℝ) → ℝ, ContDiff ℝ 2 g ∧ HasCompactSupport g ∧
      (∃ C₁ C₂ : ℝ≥0, (∀ x i, ‖vectorPartial g i x‖ ≤ (C₁ : ℝ)) ∧
        ∀ x i j, ‖vectorSecondPartial g i j x‖ ≤ (C₂ : ℝ)) ∧
      ∀ x, ‖x‖ ≤ (R : ℝ) → g x = f x ∧
        (∀ i, vectorPartial g i x = vectorPartial f i x) ∧
        ∀ i j, vectorSecondPartial g i j x = vectorSecondPartial f i j x := by
  classical
  let b : ContDiffBump (0 : ι → ℝ) :=
    ⟨(R : ℝ)+1,(R : ℝ)+2,by positivity,by linarith⟩
  let g : (ι → ℝ) → ℝ := fun x => b x*f x
  have hgc : ContDiff ℝ 2 g := b.contDiff.mul hf
  have hgs : HasCompactSupport g := b.hasCompactSupport.mul_right
  refine ⟨g,hgc,hgs,compactSupport_vector_derivative_bounds g hgc hgs,?_⟩
  intro x hx
  have hxb : x ∈ Metric.ball (0 : ι → ℝ) b.rIn := by
    rw [Metric.mem_ball,dist_zero_right]
    change ‖x‖ < (R : ℝ)+1
    linarith only [hx]
  have heq : g =ᶠ[nhds x] f := by
    filter_upwards [b.eventuallyEq_one_of_mem_ball hxb] with y hy
    change b y*f y=f y
    change b y=(1 : ℝ) at hy
    rw [hy,one_mul]
  exact ⟨heq.self_of_nhds,fun i => congrArg (fun L => L (Pi.single i 1)) (heq.fderiv_eq (𝕜 := ℝ)),
    fun i j => congrArg (fun L => L (Pi.single i 1) (Pi.single j 1)) ((heq.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ))⟩
end LaguerreGeneral.Internal
