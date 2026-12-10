import GLNSpde.Entire.GLLocalResidualMartingales
import GLNSpde.Entire.GLProposition220Contours
import GLNSpde.Entire.PositiveGLGibbsExteriorProposition216
import GLNSpde.Entire.PositiveGLTheorem14

/-! The actual particle equation of Proposition 2.20 and the assembled
Theorem 1.4 for arXiv:2605.06429v1. -/

namespace GLNSpde
open Draft

/-- The stochastic contour proof on the actual GL law gives the projected
particle system for each strict positive start. -/
theorem proposition220_proved (θ : ℝ) (v : UpsilonPlus) (hv : strictPositive v.val.1) :
    solvesSDE (glBoundaryPathFamily θ v) (fun u => u.val.1) (fun u => u.val.1)
      (glParticleDrift θ) :=
  proposition220_proved_contours θ v hv

 
theorem theorem14_proved (θ : ℝ) : theorem14 θ :=
  theorem14_of_particleSDE_and_gibbs θ (proposition220_proved θ)
    (proposition216_exponentialBrownianGibbs θ)

end GLNSpde
