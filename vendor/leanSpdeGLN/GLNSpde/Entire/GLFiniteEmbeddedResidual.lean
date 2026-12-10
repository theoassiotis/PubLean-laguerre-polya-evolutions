import GLNSpde.Entire.RiderValkoISDEPathSpace
import GLNSpde.Entire.RiderValkoISDESDE
import GLNSpde.Finite.ParticleIto
import ISDE.Characteristic.EmbeddedResidualMartingales
import ISDE.Finite.SymmetricGenerator

/-! The finite GL residual in the native ISDE enhanced coordinates. The
edge scaling divides by rank and the GL model has no immigration. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace GLNSpde
open Draft

/-- The actual embedded finite GL law, in the state space used by the
checked ISDE convergence and Brownian reconstruction. -/
def glFiniteEnhancedISDELaw (θ : ℝ) {n : ℕ} (x : WPlus n) : PathLaw ISDE.OmegaPlus :=
  (closedGLFiniteLaw θ x).map ISDE.embedUnscaledPath

/-- Remove the finite immigration in the native residual. The correction is
deterministic, tends uniformly to zero on bounded time intervals, and is used
for every label by convention. Stochastic tests use labels in the finite rank. -/
def glFiniteEmbeddedResidual (θ : ℝ) (n i : ℕ) (t : Time) (p : Path ISDE.OmegaPlus) : ℝ :=
  ISDE.finiteEmbeddedResidual (-θ) n i t p + (t : ℝ) / (2 * ((n : ℝ) + 1))

@[simp] theorem glFiniteEmbeddedResidual_zero (θ : ℝ) (n i : ℕ) (p : Path ISDE.OmegaPlus) :
    glFiniteEmbeddedResidual θ n i 0 p = 0 := by
  simp [glFiniteEmbeddedResidual]

theorem stronglyAdapted_glFiniteEmbeddedResidual (θ : ℝ) (n i : ℕ) :
    StronglyAdapted ISDE.pathFiltration (glFiniteEmbeddedResidual θ n i) := fun t =>
  (ISDE.stronglyAdapted_finiteEmbeddedResidual (-θ) n i t).add stronglyMeasurable_const

theorem continuous_glFiniteEmbeddedResidual_of_strict (θ : ℝ) (n i : ℕ) (p : Path ISDE.OmegaPlus)
    (hp : ∀ t, StrictAnti (ISDE.takeFinitePath (n+1) p t).val) :
    Continuous (fun t => glFiniteEmbeddedResidual θ n i t p) :=
  (ISDE.continuous_finiteEmbeddedResidual_of_strict (-θ) n i p hp).add
    (continuous_subtype_val.div_const _)

theorem measurable_uncurry_glFiniteEmbeddedResidual (θ : ℝ) (n i : ℕ) :
    Measurable (Function.uncurry (glFiniteEmbeddedResidual θ n i)) :=
  (ISDE.measurable_uncurry_finiteEmbeddedResidual (-θ) n i).add
    ((measurable_coe_nnreal_real.comp measurable_fst).div_const _)

theorem glFiniteEnhancedISDELaw_eq (θ : ℝ) {n : ℕ} (x : WPlus n) :
    glFiniteEnhancedISDELaw θ x = positiveISDEPathLaw (glFiniteEnhancedLaw (closedGLFiniteLaw θ x)) := by
  apply Subtype.ext
  change ((closedGLFiniteLaw θ x : Measure (Path (WPlus n))).map ISDE.embedUnscaledPath) =
    ((closedGLFiniteLaw θ x : Measure (Path (WPlus n))).map glFiniteEnhancedPath).map
      positiveISDEPathHomeomorph
  rw [Measure.map_map positiveISDEPathHomeomorph.measurable continuous_glFiniteEnhancedPath.measurable]
  congr 1
  funext p
  apply ContinuousMap.ext
  intro t
  exact (positiveISDEOmega_glFiniteEnhancedRow (p t)).symm

theorem takeFinitePath_embedUnscaledPath {n : ℕ} (p : Path (WPlus n)) :
    ISDE.takeFinitePath n (ISDE.embedUnscaledPath p) =
      (⟨ISDE.scaleFiniteRow, ISDE.continuous_scaleFiniteRow⟩ : C(WPlus n, WPlus n)).comp p := by
  apply ContinuousMap.ext
  intro t
  exact ISDE.takeFiniteRow_embedScaled (ISDE.scaleFiniteRow (p t))

/-- On an embedded finite path the corrected native residual is exactly
the residual of the edge-scaled GL equation. -/
theorem glFiniteEmbeddedResidual_embedUnscaledPath (θ : ℝ) (n : ℕ) (i : Fin (n+1))
    (p : Path (WPlus (n+1))) (t : Time)
    (h : IntervalIntegrable (fun r : ℝ => glFiniteDrift θ (scaledRow (p r.toNNReal).val) i)
      volume 0 (t : ℝ)) :
    glFiniteEmbeddedResidual θ n i.val t (ISDE.embedUnscaledPath p) =
      scaledRow (p t).val i - scaledRow (p 0).val i -
        ∫ r in Ioc (0 : ℝ) (t : ℝ), glFiniteDrift θ (scaledRow (p r.toNNReal).val) i := by
  have hRank : (↑(n+1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  have hDrift (r : ℝ) : ISDE.finiteDrift (-θ) i (ISDE.scaleFiniteRow (p r.toNNReal)) =
      glFiniteDrift θ (scaledRow (p r.toNNReal).val) i + 1 / (2 * ((n : ℝ) + 1)) := by
    rw [ISDE.Finite.finiteDrift_scaleFiniteRow, riderValko_nativeDrift_eq, glFiniteDrift_scaledRow]
    unfold rvFiniteDrift glFiniteDrift
    rw [hRank]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn]
    ring
  have hConst : IntervalIntegrable (fun _ : ℝ => (1 : ℝ) / (2 * ((n : ℝ) + 1)))
      volume 0 (t : ℝ) := intervalIntegrable_const
  rw [glFiniteEmbeddedResidual, ISDE.finiteEmbeddedResidual, dite_eq_left i.isLt,
    takeFinitePath_embedUnscaledPath, ISDE.Finite.finiteParticleResidual]
  simp only [ISDE.Finite.finiteDriftRate, ContinuousMap.comp_apply]
  change scaledRow (p t).val i - scaledRow (p 0).val i -
      (∫ r in (0 : ℝ)..(t : ℝ), ISDE.finiteDrift (-θ) i (ISDE.scaleFiniteRow (p r.toNNReal))) +
        (t : ℝ) / (2 * ((n : ℝ) + 1)) = _
  simp_rw [hDrift]
  rw [intervalIntegral.integral_add h hConst, intervalIntegral.integral_const, sub_zero,
    intervalIntegral.integral_of_le t.coe_nonneg, smul_eq_mul]
  ring

end GLNSpde
