import GLNSpde.Entire.PositiveGLISDENonintersection
import GLNSpde.Stochastic.HomeomorphMarkov

/-! Assembly of the unchanged Theorem 1.4 statement, with the two
remaining strict-start conclusions kept as separate hypotheses. -/

noncomputable section

open MeasureTheory ProbabilityTheory

namespace GLNSpde
open Draft

theorem theorem14_of_particleSDE_and_gibbs (θ : ℝ)
    (hSDE : ∀ v : UpsilonPlus, strictPositive v.val.1 →
      solvesSDE (glBoundaryPathFamily θ v) (fun u => u.val.1) (fun u => u.val.1)
        (glParticleDrift θ))
    (hGibbs : ∀ v : UpsilonPlus, strictPositive v.val.1 →
      exponentialBrownianGibbs (glBoundaryPathFamily θ v)) :
    theorem14 θ := by
  let hfinite := closedGLFiniteFamily_specifiesFiniteLaws θ
  refine ⟨fun _ => closedGLFiniteLaw θ, hfinite, proposition24_proved θ, ?_⟩
  intro X hF hX
  have hEq := (proposition24_proved θ).unique ⟨hF, hX⟩ (glBoundaryPathFamily_spec θ)
  subst X
  refine ⟨fun v hv => ⟨proposition25_strict θ v hv, hSDE v hv, hGibbs v hv⟩, ?_⟩
  obtain ⟨_, K, hK, hMarkov, _⟩ := glBoundaryPathFamily_spec θ |>.1
  refine ⟨fun v => positiveCanonicalPathLaw (glBoundaryPathFamily θ v),
    glEntirePathLimit_of_glEnhancedPathLimit (glBoundaryPathFamily_spec θ).2,
    fun t => transportKernel positiveCanonicalHomeomorph (K t), ?_, ?_,
    glBoundaryEntireLaw_tendsto_constantOne θ⟩
  · intro t
    let _ := hK t
    exact isMarkovKernel_transportKernel positiveCanonicalHomeomorph (K t)
  · intro v
    exact ⟨isMarkovLaw_map_homeomorph positiveCanonicalHomeomorph
      (isMarkovLaw_of_isStrongMarkovLaw (hMarkov v)),
      glSPDE_of_glEnhancedPathLimit θ hfinite (glBoundaryPathFamily_spec θ).2 v⟩

end GLNSpde
