import GLNSpde.Boundary.PositiveGLISDESemigroup
import GLNSpde.Boundary.PositiveGLPathTightLimit
import GLNSpde.Entire.PositiveTraceLimit
import ISDE.Intertwiners.ApproximatePathTightness

/-! Proposition 2.4 of arXiv:2605.06429v1. The continuous-path tightness
step uses the general checked ISDE convergence result. -/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ZeroAtInfty

namespace GLNSpde
open Draft

/-- The finite GL laws are tight on the literal compact-open enhanced
path space, for every array with converging enhanced initial states. -/
theorem glFiniteEnhancedPathTight_proved (θ : ℝ) : glFiniteEnhancedPathTight θ := by
  intro v a ha
  let e (n : ℕ) : C(WPlus (n+1), UpsilonPlus) := ⟨glFiniteEnhancedRow, continuous_glFiniteEnhancedRow⟩
  let ν (n : ℕ) := diracProba (a n)
  have hs : Tendsto (fun n => e n (a n)) atTop (𝓝 v) := tendsto_subtype_rng.mpr ha
  have he (n : ℕ) : (ν n).map (e n) = diracProba (e n (a n)) := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_dirac' (e n).continuous.measurable (a n)
  have hν : Tendsto (fun n => (ν n).map (e n)) atTop (𝓝 (diracProba v)) := by
    simp_rw [he]
    exact (continuous_diracProba.tendsto v).comp hs
  have h := ISDE.isTightMeasureSet_embeddedFinitePaths_of_semigroupApproximation
    (glBoundaryISDESemigroup_isFeller θ) (glFiniteISDESemigroup_isFeller θ)
    (glFiniteISDEPathFamily θ) e glFiniteEnhancedPullback
    glFiniteEnhancedPullback_apply (glISDEUniformSemigroupApproximation θ) ν hν
  have hPaths (n : ℕ) : ISDE.embeddedFinitePathLaw (glFiniteISDEPathFamily θ) e ν n =
      glFiniteEnhancedLaw (closedGLFiniteLaw θ (a n)) := by
    rw [ISDE.embeddedFinitePathLaw, show ν n = diracProba (a n) from rfl,
      glFiniteISDEPathFamily_dirac]
    rfl
  simpa only [hPaths] using h

/-- Proposition 2.4 for the actual closed finite GL laws and all enhanced
starts, in the compact-open topology of continuous paths. -/
theorem proposition24_proved (θ : ℝ) :
    ∃! X : PathFamily UpsilonPlus, isFellerDiffusion X ∧
      glEnhancedPathLimit (fun _ => closedGLFiniteLaw θ) X :=
  glEnhancedPathLimit_existsUnique_of_tight θ (glFiniteEnhancedPathTight_proved θ)

/-- The unique limiting positive GL path family selected by Proposition 2.4. -/
def glBoundaryPathFamily (θ : ℝ) : PathFamily UpsilonPlus :=
  (proposition24_proved θ).exists.choose

theorem glBoundaryPathFamily_spec (θ : ℝ) :
    isFellerDiffusion (glBoundaryPathFamily θ) ∧
      glEnhancedPathLimit (fun _ => closedGLFiniteLaw θ) (glBoundaryPathFamily θ) :=
  (proposition24_proved θ).exists.choose_spec

/-- Proposition 2.18 for the actual GL path limit. -/
theorem proposition218_proved (θ : ℝ) :
    ∃ G : UpsilonPlus → PathLaw LPPlus,
      glEntirePathLimit (fun _ => closedGLFiniteLaw θ) (glBoundaryPathFamily θ) G ∧
      ∃ K : Time → Kernel LPPlus LPPlus, (∀ t, IsMarkovKernel (K t)) ∧
        ∀ v, isMarkovLaw K (G v) ∧ solvesSPDE Subtype.val (G v) (glDrift θ) 1 :=
  proposition218_of_glEnhancedPathLimit θ (closedGLFiniteFamily_specifiesFiniteLaws θ)
    (glBoundaryPathFamily_spec θ).2 (glBoundaryPathFamily_spec θ).1

/-- The actual positive entire GL evolution tends to the constant one
under the paper's strictly negative drift condition. -/
theorem glBoundaryEntireLaw_tendsto_constantOne (θ : ℝ) (hθ : θ < 0) :
    ∃ μ : ProbabilityMeasure LPPlus, isConstantOneLaw μ ∧
      ∀ v, Tendsto (evaluationLaw (positiveCanonicalPathLaw (glBoundaryPathFamily θ v)))
        atTop (𝓝 μ) :=
  glEntireLaw_tendsto_constantOne θ hθ (closedGLFiniteFamily_specifiesFiniteLaws θ)
    (glBoundaryPathFamily_spec θ).2

end GLNSpde
