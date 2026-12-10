import ISDE.Intertwiners.EmbeddedPathLimitTests
import ISDE.Intertwiners.PhysicalPathTightness

/-! Pass the exact finite Markov identities to cluster points of the
embedded spectral paths, using the uniform semigroup approximation. -/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped BigOperators BoundedContinuousFunction NNReal ProbabilityTheory Topology ZeroAtInfty

namespace ISDE

open ISDE.Finite

private theorem matrixPathLaw_markovOnPathPast (η : ℝ) (N : ℕ) (ν : ProbabilityMeasure (WFin N)) :
    MarkovOnPathPast (finiteMatrixEigenvalueSemigroup η N)
      (pathLaw (finiteMatrixSpectralPathFamily η N) ν).toMeasure :=
  MarkovOnPathPast.mix (finiteMatrixSpectralPathKernel η N) ν.toMeasure fun x =>
    (markovOnPathPast_iff_events _ _).mpr (finiteMatrixSpectralPathKernel_onPastEvent η x)

theorem timeLaw_zero_finiteMatrixEmbeddedPathLaw (η : ℝ) (n : ℕ) (ν : ProbabilityMeasure (WFin (n+1))) :
    timeLaw (finiteMatrixEmbeddedPathLaw η n ν) 0 = ν.map embedUnscaled := by
  apply ProbabilityMeasure.toMeasure_injective
  let Q := finiteMatrixSpectralPathFamily η (n+1)
  change ((pathLaw Q ν).toMeasure.map embedUnscaledPath).map (fun p => p 0) = ν.toMeasure.map embedUnscaled
  have h₀ : (pathLaw Q ν).toMeasure.map (fun p : Path (WFin (n+1)) => p 0) = ν.toMeasure :=
    congrArg ProbabilityMeasure.toMeasure (timeLaw_zero_of_pathLaw Q ν)
  rw [← h₀, Measure.map_map (ContinuousMap.measurable_eval 0) measurable_embedUnscaledPath,
    Measure.map_map continuous_embedUnscaled.measurable (ContinuousMap.measurable_eval 0)]
  rfl

theorem timeLaw_zero_of_finiteMatrixEmbeddedPathLaw_clusterPoint (η : ℝ)
    (ν : ∀ n, ProbabilityMeasure (WFin (n+1))) {νLim : ProbabilityMeasure OmegaPlus}
    (hν : Tendsto (fun n => (ν n).map embedUnscaled) atTop (𝓝 νLim))
    {μ : ProbabilityMeasure (Path OmegaPlus)}
    (hμ : MapClusterPt μ atTop (fun n => finiteMatrixEmbeddedPathLaw η n (ν n))) :
    timeLaw μ 0 = νLim := by
  have hCont : Continuous (fun ρ : ProbabilityMeasure (Path OmegaPlus) => timeLaw ρ 0) :=
    ProbabilityMeasure.continuous_map (continuous_id.eval continuous_const)
  have hθ : Tendsto (fun n => timeLaw (finiteMatrixEmbeddedPathLaw η n (ν n)) 0) atTop (𝓝 νLim) := by
    simpa only [timeLaw_zero_finiteMatrixEmbeddedPathLaw] using hν
  exact eq_of_nhds_neBot ((hμ.continuousAt_comp hCont.continuousAt).clusterPt.mono hθ)

set_option maxHeartbeats 1200000 in
/-- Every continuous subsequential limit of the actual embedded finite
laws satisfies the boundary Markov test identity for finite past observations. -/
theorem finiteMatrixEmbeddedPathLaw_clusterPoint_markov_test (η : ℝ)
    (hC : ∀ n, IsGeneratorCore (isFeller_finiteMatrixEigenvalueSemigroup η (n+1)).operator
      (finiteSymmetricCoreTests (n+1))) (ν : ∀ n, ProbabilityMeasure (WFin (n+1)))
    {μ : ProbabilityMeasure (Path OmegaPlus)}
    (hμ : MapClusterPt μ atTop (fun n => finiteMatrixEmbeddedPathLaw η n (ν n)))
    (s t : Time) (I : Finset (Iic s)) (g : I → C₀(OmegaPlus, ℝ)) (f : C₀(OmegaPlus, ℝ)) :
    (∫ p, (∏ i, g i (p i.val.val)) * f (p (s+t)) ∂μ.toMeasure) =
      ∫ p, (∏ i, g i (p i.val.val)) * (isFeller_inverseLaguerreBoundarySemigroup η).operator t f (p s) ∂μ.toMeasure := by
  let Fn (n : ℕ) := isFeller_finiteMatrixEigenvalueSemigroup η (n+1)
  let Q (n : ℕ) := finiteMatrixSpectralPathFamily η (n+1)
  let e (n : ℕ) : C(WFin (n+1), OmegaPlus) := ⟨embedUnscaled, continuous_embedUnscaled⟩
  let π := fun n => pullbackUnscaledCLM (Nat.succ_pos n)
  exact embeddedFinitePathLaw_clusterPoint_markov_test (isFeller_inverseLaguerreBoundarySemigroup η)
    Fn Q e π (fun _ _ _ => rfl) (inverseLaguerre_uniformSemigroupApproximation η hC) ν hμ s t I g f

end ISDE
