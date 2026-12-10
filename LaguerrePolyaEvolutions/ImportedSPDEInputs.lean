import LaguerrePolyaEvolutions.ResultsFromEnhancedLimits
import GLNSpde.Boundary.PositiveGLISDEPathLimit
import GLNSpde.Entire.RiderValkoISDEFiniteUniqueness
import GLNSpde.Entire.HuaPickrellISDESPDE
import GLNSpde.Finite.MatrixGLSpectralClosedIdentification

/-! Receiving adapters for the checked weak-existence and matrix inputs in
Assiotis–Mirsajjadi, arXiv:2605.06429v1, used by Assiotis–Li. -/

noncomputable section

open Filter
open GLNSpde GLNSpde.Draft
open scoped Topology

namespace LaguerrePolyaEvolutions

/-- Proposition 2.4 supplies the global enhanced GL path limits. -/
theorem glEnhancedPathLimitInput_imported : GLEnhancedPathLimitInput :=
  fun θ => ⟨glBoundaryPathFamily θ, (glBoundaryPathFamily_spec θ).2⟩

/-- The finite native Rider–Valkó law and its enhanced point-path limit supply
the dynamic input of the Rider–Valkó branch of Theorem 1.6. -/
theorem riderValkoEnhancedPathLimitInput_imported : RiderValkoEnhancedPathLimitInput := by
  intro ν v
  let a := positiveApproximation v
  let μ (n : ℕ) := riderValkoISDEFiniteLaw ν (a n)
  refine ⟨a, μ, fun n => glFiniteEnhancedLaw (μ n), riderValkoISDEEnhancedPointLaw ν v,
    tendsto_positiveApproximation v, ?_, ?_, ?_⟩
  · intro n
    exact ⟨riderValkoISDEFiniteLaw_startsAt ν (a n), riderValkoISDEFiniteLaw_solvesSDE ν (a n)⟩
  · intro n
    exact (glFiniteEnhancedLaw_graph_iff _ _).mpr rfl
  · exact tendsto_riderValkoISDEEnhancedPointPaths ν v a (tendsto_positiveApproximation v)

/-- The finite native Hua–Pickrell law and its enhanced point-path limit supply
the dynamic input of the Cauchy branch of Theorem 1.6. -/
theorem huaPickrellEnhancedPathLimitInput_imported : HuaPickrellEnhancedPathLimitInput := by
  intro s v
  obtain ⟨a, ha⟩ := exists_huaPickrellFiniteSignedApproximation v
  let μ (n : ℕ) := huaPickrellISDEFinitePointLaw s n (a n)
  refine ⟨a, μ, fun n => finiteSignedEnhancedLaw (μ n), huaPickrellISDEEnhancedPointLaw s v, ?_, ?_, ?_, ?_⟩
  · simpa only [Function.comp_def, finiteSignedState_data] using continuous_subtype_val.continuousAt.tendsto.comp ha
  · intro n
    exact huaPickrellISDEFinitePointLaw_solvesSDE s n (a n)
  · intro n
    exact finiteSignedEnhancedLaw_graph (μ n)
  · exact tendsto_huaPickrellISDEEnhancedPointPaths s a v ha

/-- The proved finite matrix spectrum identification at parameter zero
specializes to identity starts at every rank. -/
theorem ahnIdentityFiniteMatrixLink_imported : AhnIdentityFiniteMatrixLink :=
  ahnIdentityFiniteMatrixLink_of_finiteGLMatrixIdentification (finiteGLMatrixIdentification_proved 0)

/-- The positive clause of Theorem 1.2 with all inputs supplied. -/
theorem theorem1_2_positive_proved : theorem1_2_positive :=
  theorem1_2_positive_of_enhancedPathLimits glEnhancedPathLimitInput_imported
    riderValkoEnhancedPathLimitInput_imported

/-- Theorem 1.2 from the finite mixed-sign dual alone. -/
theorem theorem1_2_of_mixedSignedDual (hMixed : signedDualMixedExternalInput) : theorem1_2 :=
  theorem1_2_of_enhancedPathLimits_and_mixedSignedDual glEnhancedPathLimitInput_imported
    riderValkoEnhancedPathLimitInput_imported huaPickrellEnhancedPathLimitInput_imported hMixed

/-- Corollary 1.4 for each supplied Ahn ensemble law. -/
theorem corollary1_4_proved : corollary1_4 :=
  corollary1_4_of_identityFiniteMatrixLink_and_glEnhancedPathLimit
    ahnIdentityFiniteMatrixLink_imported (glBoundaryPathFamily_spec 0).2

end LaguerrePolyaEvolutions
