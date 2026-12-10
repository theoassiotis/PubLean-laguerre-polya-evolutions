module

public import GLNSpde.Boundary.PositiveGLFixedTimeFinite

/-! Fixed-time convergence of every genuine lower Haar projection of the
finite GL transition laws. The conclusion is an actual projection of the
constructed boundary evolution, not an assumed boundary process. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace GLNSpde
open Draft OrbitalBeta.Foundations

/-- First evolve the actual upper finite GL law, then project by the true
all-rank Haar corner link. -/
def glPositiveFiniteProjectedTransitionLaw (θ : ℝ) (t : Time) (k m : ℕ)
    (x : WPlus (k+m+1)) : ProbabilityMeasure (WPlus (k+1)) :=
  ((glPositiveDownRowKernel k m ∘ₖ closedGLTransitionKernel θ t) x).toProbabilityMeasure

/-- Exact finite consistency, before taking a limit. -/
theorem glPositiveFiniteProjectedTransitionLaw_eq (θ : ℝ) (t : Time) (k m : ℕ)
    (x : WPlus (k+m+1)) :
    glPositiveFiniteProjectedTransitionLaw θ t k m x =
      (closedGLTransitionKernel θ t ∘ₘ (glPositiveFiniteOrbitalLaw k m x : Measure (WPlus (k+1)))).toProbabilityMeasure := by
  apply ProbabilityMeasure.toMeasure_injective
  change (glPositiveDownRowKernel k m ∘ₖ closedGLTransitionKernel θ t) x =
    closedGLTransitionKernel θ t ∘ₘ (glPositiveDownRowKernel k m x)
  rw [glPositiveDownRowKernel_intertwines]
  rfl

/-- At any fixed time, every fixed lower Haar projection of the finite GL
law converges to the same projection of the actual boundary evolution. -/
theorem glPositiveFiniteProjectedTransitionLaw_tendsto (θ : ℝ) (t : Time)
    (a : (n : ℕ) → WPlus (n+1)) (v : UpsilonPlus)
    (ha : Tendsto (fun n => positiveEmbedding (a n).val) atTop (𝓝 v.val)) (k : ℕ) :
    Tendsto (fun m => glPositiveFiniteProjectedTransitionLaw θ t k m (a (k+m))) atTop
      (𝓝 (glPositiveProjections
        (glPositiveTransitionProbability glPositiveOrbitalClassification_proved θ t v) k)) := by
  have ht := tendsto_comp_probabilityMeasure (closedGLTransitionKernel (n := k+1) θ t)
    (continuous_closedGLTransitionKernel θ t) (glPositiveFiniteOrbitalLaw_tendsto a v ha k)
  have he : glPositiveProjections (glPositiveTransitionProbability glPositiveOrbitalClassification_proved θ t v) k =
      (closedGLTransitionKernel θ t ∘ₘ (glPositiveOrbitalBoundaryLink k v)).toProbabilityMeasure := by
    apply ProbabilityMeasure.toMeasure_injective
    exact glPositiveTransitionProbability_projects glPositiveOrbitalClassification_proved θ t v k
  simpa only [glPositiveFiniteProjectedTransitionLaw_eq, he, Measure.coe_toProbabilityMeasure] using ht

end GLNSpde
