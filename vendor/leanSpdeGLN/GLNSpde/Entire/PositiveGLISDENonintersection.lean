import GLNSpde.Entire.PositiveGLGapBounds
import GLNSpde.Finite.GLCrossGapISDEGenerator
import GLNSpde.Finite.StrictGLBarrierMaximalActual
import GLNSpde.Boundary.PositiveGLISDEPathLimit

/-! Nonintersection of the actual GL boundary paths, Proposition 2.5. -/

noncomputable section

open MeasureTheory ProbabilityTheory

namespace GLNSpde
open Draft

/-- The finite stopped cross-gap bound for the actual GL laws. -/
theorem glFiniteCrossGapMaximal_proved (θ : ℝ) : glFiniteCrossGapMaximal θ := by
  intro n x k hk T R hR
  let cut : Fin (n+1) := ⟨k+1, hk⟩
  apply closedGLFiniteLaw_barrier_maximal θ x (glCrossGapLyapunov cut.val)
    (fun _ hz => contDiffAt_glCrossGapLyapunov cut hz) _ _ T hR
  · intro z hz
    let y : StrictWPlus (n+1) :=
      ⟨⟨z, hz.1.antitone, fun i => (hz.2 i).le⟩, hz⟩
    exact glCrossGapLyapunov_nonneg cut.val y
  · intro z hz
    let y : StrictWPlus (n+1) :=
      ⟨⟨z, hz.1.antitone, fun i => (hz.2 i).le⟩, hz⟩
    exact glStrictFormalGenerator_crossGap_nonpos θ cut y

/-- From strictly ordered positive enhanced data, every coordinate of the
actual GL boundary process stays positive and every pair remains distinct,
simultaneously over all times. -/
theorem proposition25_strict (θ : ℝ) (v : UpsilonPlus) (hv : strictPositive v.val.1) :
    ∀ᵐ p ∂(glBoundaryPathFamily θ v : Measure (Path UpsilonPlus)),
      ∀ t : Time, strictPositive (p t).val.1 :=
  glEnhancedPathLimit_strict_of_finiteMaximal θ (glBoundaryPathFamily_spec θ).2
    (glFiniteCrossGapMaximal_proved θ) v hv

end GLNSpde
