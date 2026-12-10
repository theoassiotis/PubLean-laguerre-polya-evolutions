import GLNSpde.Entire.RiderValkoISDEPathSpace
import ISDE.Theorem1_3

/-! The published physical Rider–Valkó Dirac-path convergence on the exact
receiving enhancement. The finite graph cores are supplied by checked ISDE
proofs; no equilibrium identification or normalization is used. -/

noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology

namespace GLNSpde
open Draft

/-- The actual native finite physical law on the raw, unscaled row. -/
def riderValkoISDEFiniteLaw (ν : ℝ) {n : ℕ} (x : WPlus n) : PathLaw (WPlus n) :=
  ISDE.pointLaw (ISDE.Finite.finiteMatrixSpectralPathFamily ν n) (positiveISDERowHomeomorph n x)

/-- The checked all-rank cores supply the native positive path family. -/
def riderValkoISDENativePathFamily (ν : ℝ) :=
  ISDE.inverseLaguerreBoundaryPathFamily ν
    (fun n => ISDE.Finite.finiteMatrixEigenvalueSemigroup_isGeneratorCore_symmetric ν (n+1))

/-- The actual native limiting Dirac path law in receiving coordinates. -/
def riderValkoISDEEnhancedPointLaw (ν : ℝ) (v : UpsilonPlus) : PathLaw UpsilonPlus :=
  riderValkoEnhancedPathLaw (ISDE.pointLaw (riderValkoISDENativePathFamily ν) (positiveISDEOmega v))

theorem riderValkoEnhancedPathLaw_embedded {n : ℕ} (μ : PathLaw (WPlus n)) :
    riderValkoEnhancedPathLaw (μ.map ISDE.embedUnscaledPath) = glFiniteEnhancedLaw μ := by
  apply Subtype.ext
  change ((μ : Measure (Path (WPlus n))).map ISDE.embedUnscaledPath).map
    positiveISDEPathHomeomorph.symm = (μ : Measure (Path (WPlus n))).map glFiniteEnhancedPath
  rw [Measure.map_map positiveISDEPathHomeomorph.symm.measurable ISDE.measurable_embedUnscaledPath]
  apply Measure.map_congr
  apply Eventually.of_forall
  intro p
  apply ContinuousMap.ext
  intro t
  exact positiveStateOfISDEOmega_embedUnscaled (p t)

/-- Exact pushforward of the pinned physical finite Dirac-path convergence:
all real drift parameters, all enhanced starts and arbitrary converging
closed finite starts, with one rank division and the full trace coordinate. -/
theorem tendsto_riderValkoISDEEnhancedPointPaths (ν : ℝ) (v : UpsilonPlus)
    (a : (n : ℕ) → WPlus (n+1))
    (ha : Tendsto (fun n => positiveEmbedding (a n).val) atTop (𝓝 v.val)) :
    Tendsto (fun n => glFiniteEnhancedLaw (riderValkoISDEFiniteLaw ν (a n))) atTop
      (𝓝 (riderValkoISDEEnhancedPointLaw ν v)) := by
  have hrow : Tendsto (fun n => glFiniteEnhancedRow (a n)) atTop (𝓝 v) :=
    tendsto_subtype_rng.mpr ha
  have hstart : Tendsto (fun n => ISDE.embedUnscaled (positiveISDERowHomeomorph (n+1) (a n))) atTop
      (𝓝 (positiveISDEOmega v)) := by
    have h := positiveISDEOmegaHomeomorph.continuous.continuousAt.tendsto.comp hrow
    change Tendsto (fun n => positiveISDEOmega (glFiniteEnhancedRow (a n))) atTop
      (𝓝 (positiveISDEOmega v)) at h
    simpa only [positiveISDEOmega_glFiniteEnhancedRow] using h
  have hNative := ISDE.tendsto_finiteMatrixEmbedded_pointLaws_to_boundaryPath ν
    (fun n => ISDE.Finite.finiteMatrixEigenvalueSemigroup_isGeneratorCore_symmetric ν (n+1))
    (positiveISDEOmega v) (fun n => positiveISDERowHomeomorph (n+1) (a n)) hstart
  have h := (ProbabilityMeasure.continuous_map positiveISDEPathHomeomorph.symm.continuous).continuousAt.tendsto.comp hNative
  change Tendsto (fun n => riderValkoEnhancedPathLaw
      ((riderValkoISDEFiniteLaw ν (a n)).map ISDE.embedUnscaledPath)) atTop
    (𝓝 (riderValkoISDEEnhancedPointLaw ν v)) at h
  simpa only [riderValkoEnhancedPathLaw_embedded] using h

end GLNSpde
