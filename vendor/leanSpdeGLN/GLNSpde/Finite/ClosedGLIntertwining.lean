module

public import GLNSpde.Finite.ClosedGLMarkov
public import GLNSpde.Finite.ClosedOrbitalIntertwining

/-! Adjacent-rank consistency for the constructed finite GL semigroups. -/

@[expose] public section
open ProbabilityTheory
namespace GLNSpde
open Draft

/-- Proposition 2.3 for the actual closed finite GL kernels, with the
genuine Haar-corner link on every top row. -/
theorem closedGLTransitionKernel_intertwining (θ : ℝ) (k : ℕ) (t : Time) :
    glClosedOrbitalLink k ∘ₖ closedGLTransitionKernel θ t =
      closedGLTransitionKernel θ t ∘ₖ glClosedOrbitalLink k :=
  glClosedOrbital_intertwining_of_strict θ k t
    (closedGLTransitionKernel θ t) (closedGLTransitionKernel θ t)
    (continuous_closedGLTransitionKernel θ t) (continuous_closedGLTransitionKernel θ t)
    (closedGLTransitionKernel_strict θ t) (closedGLTransitionKernel_strict θ t)
    (denseRange_strictWPlus_val _)

end GLNSpde
