import GLNSpde.Entire.HuaPickrellISDEEmbedding
import GLNSpde.Entire.HuaPickrellISDEPathSpace
import ISDE.Intertwiners.HuaPickrellBoundaryPaths

/-! The pinned actual Cauchy path convergence, transported to the exact
receiving signed enhancement. No equilibrium kernel normalization is used. -/

noncomputable section

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology

set_option backward.isDefEq.respectTransparency false

namespace GLNSpde
open Draft

def finiteSignedEnhancedPath {n : ℕ} (p : Path (W n)) : Path Upsilon :=
  (⟨finiteSignedState,continuous_finiteSignedState⟩ : C(W n,Upsilon)).comp p

theorem continuous_finiteSignedEnhancedPath {n : ℕ} :
    Continuous (finiteSignedEnhancedPath (n := n)) := ContinuousMap.continuous_postcomp _

def finiteSignedEnhancedLaw {n : ℕ} (μ : PathLaw (W n)) : PathLaw Upsilon :=
  μ.map finiteSignedEnhancedPath

theorem finiteSignedEnhancedLaw_graph {n : ℕ} (μ : PathLaw (W n)) :
    graphLaw (fun p q => ∀ t, (q t).1 = signedEmbedding (p t).1) μ (finiteSignedEnhancedLaw μ) :=
  ⟨finiteSignedEnhancedPath,continuous_finiteSignedEnhancedPath.measurable,
    Eventually.of_forall fun p t => finiteSignedState_data (p t), rfl⟩

def huaPickrellISDEFiniteMixedLaw (s : ℂ) (n : ℕ) (ρ : ProbabilityMeasure (W (n+1))) :
    PathLaw (W (n+1)) := ISDE.pathLaw (ISDE.huaPickrellFinitePathFamily s n) ρ

def huaPickrellISDEEnhancedLaw (s : ℂ) (ρ : ProbabilityMeasure Upsilon) : PathLaw Upsilon :=
  huaPickrellEnhancedPathLaw (ISDE.pathLaw (ISDE.huaPickrellCanonicalBoundaryPathFamily s)
    (ρ.map signedISDEOmegaHomeomorph))

theorem huaPickrellISDE_initial_embedding_law (n : ℕ) (ρ : ProbabilityMeasure (W (n+1))) :
    ρ.map (ISDE.embedOrbitalRowMap n) =
      (ρ.map finiteSignedState).map signedISDEOmegaHomeomorph := by
  apply Subtype.ext
  change (ρ : Measure (W (n+1))).map (ISDE.embedOrbitalRowMap n) =
    ((ρ : Measure (W (n+1))).map finiteSignedState).map signedISDEOmegaHomeomorph
  rw [Measure.map_map signedISDEOmegaHomeomorph.measurable continuous_finiteSignedState.measurable]
  apply Measure.map_congr
  exact Eventually.of_forall fun x => (signedISDEOmega_finiteSignedState n x).symm

theorem huaPickrellEnhancedPathLaw_embedded (n : ℕ) (μ : PathLaw (W (n+1))) :
    huaPickrellEnhancedPathLaw (μ.map (ISDE.embeddedPath (ISDE.embedOrbitalRowMap n))) =
      finiteSignedEnhancedLaw μ := by
  apply Subtype.ext
  change ((μ : Measure (Path (W (n+1)))).map (ISDE.embeddedPath (ISDE.embedOrbitalRowMap n))).map
    signedISDEPathHomeomorph.symm = (μ : Measure (Path (W (n+1)))).map finiteSignedEnhancedPath
  rw [Measure.map_map signedISDEPathHomeomorph.symm.measurable
    (ISDE.continuous_embeddedPath (ISDE.embedOrbitalRowMap n)).measurable]
  apply Measure.map_congr
  apply Eventually.of_forall
  intro p
  apply ContinuousMap.ext
  intro t
  exact signedStateOfISDEOmega_embedOrbitalRow n (p t)

/-- Arbitrary varying finite initial laws converge in the exact enhanced
path topology as soon as their correctly normalized enhanced starts do. -/
theorem tendsto_huaPickrellISDEEnhancedPaths_of_initial_laws (s : ℂ)
    (ρN : (n : ℕ) → ProbabilityMeasure (W (n+1))) (ρ : ProbabilityMeasure Upsilon)
    (hρ : Tendsto (fun n => (ρN n).map finiteSignedState) atTop (𝓝 ρ)) :
    Tendsto (fun n => finiteSignedEnhancedLaw (huaPickrellISDEFiniteMixedLaw s n (ρN n)))
      atTop (𝓝 (huaPickrellISDEEnhancedLaw s ρ)) := by
  have hStart : Tendsto (fun n => (ρN n).map (ISDE.embedOrbitalRowMap n)) atTop
      (𝓝 (ρ.map signedISDEOmegaHomeomorph)) := by
    have h := (ProbabilityMeasure.continuous_map signedISDEOmegaHomeomorph.continuous).continuousAt.tendsto.comp hρ
    simpa only [huaPickrellISDE_initial_embedding_law, Function.comp_def] using h
  have hNative := ISDE.tendsto_huaPickrellCanonicalBoundaryPaths_of_initial_laws s ρN hStart
  have h := (ProbabilityMeasure.continuous_map signedISDEPathHomeomorph.symm.continuous).continuousAt.tendsto.comp hNative
  change Tendsto (fun n => huaPickrellEnhancedPathLaw
      (ISDE.embeddedFinitePathLaw (ISDE.huaPickrellFinitePathFamily s) ISDE.embedOrbitalRowMap ρN n))
    atTop (𝓝 (huaPickrellISDEEnhancedLaw s ρ)) at h
  have he (n : ℕ) : huaPickrellEnhancedPathLaw
      (ISDE.embeddedFinitePathLaw (ISDE.huaPickrellFinitePathFamily s) ISDE.embedOrbitalRowMap ρN n) =
        finiteSignedEnhancedLaw (huaPickrellISDEFiniteMixedLaw s n (ρN n)) := by
    exact huaPickrellEnhancedPathLaw_embedded n (huaPickrellISDEFiniteMixedLaw s n (ρN n))
  exact h.congr' (Eventually.of_forall he)

end GLNSpde
