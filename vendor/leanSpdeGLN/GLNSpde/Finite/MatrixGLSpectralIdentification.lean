module

public import GLNSpde.Finite.MatrixGLSpectralGlobalLaw
public import GLNSpde.Finite.MatrixGLClosedStarts

/-! Identify the actual weak matrix laws, and extend the common diagonal
coupling continuously through all closed-chamber starts. -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators NNReal ENNReal Topology
open MatrixBougerol.MultiplicativeCoordinates
namespace GLNSpde
open Draft

/-- At a deterministic simple positive spectrum the actual normalized
matrix path law is exactly the closed finite GL particle law. -/
theorem glMatrix_edgeSpectrumLaw_eq_closed_of_strict {n : ℕ}
    (θ : ℝ) (A : ComplexMatrix n) (x : StrictWPlus n) (hx : glMatrix_sortedGram A = x.val)
    {μ : PathLaw (ComplexMatrix n)} (hμ0 : startsAt μ A) (hμ : solvesGLMatrix θ μ) :
    μ.map glMatrix_edgeSpectrumPath = closedGLFiniteLaw θ x.val := by
  rcases hμ with ⟨Ω, m, P, F, Y, B, hY, hmap, hYa, hB, _, hYI⟩
  have h0 : ∀ᵐ ω ∂(P : Measure Ω), Y ω 0 = A := by
    have h : ∀ᵐ p ∂(P : Measure Ω).map Y, p 0 = A := hmap ▸ hμ0
    exact (ae_map_iff hY.aemeasurable
      (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const)).mp h
  let R : Process Ω (ComplexMatrix n) := fun t ω => Y ω t
  let ξ := (positiveLogChamberHomeomorph n).symm x
  have hin : ∀ᵐ ω ∂(P : Measure Ω), spectralChartEdgeLogProcess R 0 ω = ξ.val := by
    filter_upwards [h0] with ω hω
    funext i
    simp only [spectralChartEdgeLogProcess, spectralChartLogEdgePath, zero_div, NNReal.coe_zero,
      mul_zero, sub_zero, R, hω, hx]
    rfl
  have hcoord (i : Fin n) : spectralChartEigenvalue i (coordinatesOfMatrix (glLeftGram A)) =
      x.val.val i := by
    rw [spectralChartEigenvalue_coordinates _ (glLeftGram_isHermitian _)]
    exact congrArg (fun z : WPlus n => z.val i) hx
  have hstr : ∀ᶠ k in atTop, ∀ᵐ ω ∂(P : Measure Ω),
      glGramCoordinates R 0 ω ∈ spectralChartCompactStratum n k := by
    filter_upwards [spectralChartCompactStratum_eventually_mem (coordinatesOfMatrix (glLeftGram A))
      (by simpa only [hcoord] using x.property.1.injective) (by simpa only [hcoord] using x.property.2)]
      with k hk
    exact h0.mono fun ω hω => by simpa only [glGramCoordinates, R, hω] using hk
  have he := glMatrix_edgeSpectrumLaw_eq_strict_of_actual θ ξ F Y hY
    (fun t => (hYa t).stronglyMeasurable) B hB hin hstr hYI
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, ← hmap,
    Measure.map_map continuous_glMatrix_edgeSpectrumPath.measurable hY,
    closedGLFiniteLaw_eq_strict, strictGLFiniteLaw]
  exact he

/-- The common identity-start matrix coupling gives the exact finite (7)
law for every canonical diagonal start, including tied and zero rows. -/
theorem glMatrix_closedParticleLaw_eq_closedGLFiniteLaw {n : ℕ} (θ : ℝ)
    {μ : PathLaw (ComplexMatrix n)} (hμ0 : startsAt μ 1) (hμ : solvesGLMatrix θ μ)
    (x : WPlus n) : glMatrix_closedParticleLaw μ x = closedGLFiniteLaw θ x := by
  have hstrict (y : StrictWPlus n) :
      glMatrix_closedParticleLaw μ y.val = closedGLFiniteLaw θ y.val := by
    let A := glMatrix_diagonalStart y.val
    have hA : IsUnit A := Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr (fun i => by
      apply isUnit_iff_ne_zero.mpr
      exact_mod_cast (Real.sqrt_pos.mpr (y.property.2 i)).ne'))
    exact glMatrix_edgeSpectrumLaw_eq_closed_of_strict θ A y (glMatrix_sortedGram_diagonalStart _)
      (by simpa only [Matrix.mul_one] using startsAt_glMatrix_leftMul A 1 hμ0)
      (solvesGLMatrix_leftMul A hA hμ)
  refine tendsto_nhds_unique ((continuous_glMatrix_closedParticleLaw μ).continuousAt.tendsto.comp
    (strictWPlusApprox_tendsto x)) ?_
  exact (((continuous_closedGLFiniteLaw θ n).continuousAt.tendsto.comp
    (strictWPlusApprox_tendsto x))).congr (fun k => (hstrict (strictWPlusApprox x k)).symm)

end GLNSpde
