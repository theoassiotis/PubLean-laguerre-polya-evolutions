import ISDE.Intertwiners.PhysicalPathLimitTests
import ISDE.Intertwiners.CanonicalMarkovUniqueness
import ISDE.Intertwiners.MarkovFromFiniteObservations

/-! The continuous path-space limit of the physical positive spectral
dynamics, conditional on the finite graph-norm cores. -/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ProbabilityTheory Topology ZeroAtInfty

namespace ISDE

open ISDE.Finite

section Feller

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [LocallyCompactSpace E] [PolishSpace E] {P : MarkovSemigroup E}

/-- A conservative Feller kernel on a locally compact Polish space is
weakly continuous in the starting point. -/
theorem IsFeller.continuous_probabilityKernel (F : IsFeller P) (t : Time) :
    letI := P.markov t
    Continuous (fun x => (P.kernel t x).toProbabilityMeasure) := by
  letI := P.markov t
  apply continuous_iff_continuousAt.mpr
  intro x
  apply probability_tendsto_of_integral_c0
  intro f
  simp only [Measure.coe_toProbabilityMeasure]
  simp_rw [← F.operator_apply]
  exact (F.operator t f).continuous.continuousAt

theorem IsFeller.continuous_integral_bounded_continuous (F : IsFeller P)
    (t : Time) (f : E →ᵇ ℝ) : Continuous (fun x => ∫ y, f y ∂P.kernel t x) := by
  letI := P.markov t
  have h := ProbabilityMeasure.continuous_iff_forall_continuous_integral.mp (F.continuous_probabilityKernel t) f
  simpa only [Measure.coe_toProbabilityMeasure] using h

end Feller

/-- Convergence on locally uniform continuous paths of the actual
embedded, unscaled finite spectral laws. The limiting law has the given
initial probability and the physical boundary Markov kernels. -/
theorem exists_inverseLaguerre_pathLimit_of_finite_symmetric_core (η : ℝ)
    (hC : ∀ n, IsGeneratorCore (isFeller_finiteMatrixEigenvalueSemigroup η (n+1)).operator
      (finiteSymmetricCoreTests (n+1))) (ν : ∀ n, ProbabilityMeasure (WFin (n+1)))
    {νLim : ProbabilityMeasure OmegaPlus}
    (hν : Tendsto (fun n => (ν n).map embedUnscaled) atTop (𝓝 νLim)) :
    ∃ μ : ProbabilityMeasure (Path OmegaPlus),
      Tendsto (fun n => finiteMatrixEmbeddedPathLaw η n (ν n)) atTop (𝓝 μ) ∧
      timeLaw μ 0 = νLim ∧ MarkovOnPathPast (inverseLaguerreBoundarySemigroup η) μ.toMeasure := by
  let μn (n : ℕ) := finiteMatrixEmbeddedPathLaw η n (ν n)
  let K := closure (range μn)
  have hTight := isTightMeasureSet_inverseLaguerre_embeddedPaths_of_finite_symmetric_core η hC ν hν
  have hK : IsCompact K := isCompact_closure_of_isTightMeasureSet (S := range μn) (by
    convert hTight using 1
    ext m
    simp [Set.mem_range, μn])
  have hmem : ∀ᶠ n in atTop, μn n ∈ K := Eventually.of_forall fun n => subset_closure (mem_range_self n)
  obtain ⟨μ,_,hμ⟩ := hK.exists_mapClusterPt (le_principal_iff.mpr (mem_map.mpr hmem))
  let F := isFeller_inverseLaguerreBoundarySemigroup η
  have hStart {ρ : ProbabilityMeasure (Path OmegaPlus)} (hρ : MapClusterPt ρ atTop μn) :
      timeLaw ρ 0 = νLim := timeLaw_zero_of_finiteMatrixEmbeddedPathLaw_clusterPoint η ν hν hρ
  have hMarkov {ρ : ProbabilityMeasure (Path OmegaPlus)} (hρ : MapClusterPt ρ atTop μn) :
      MarkovOnPathPast (inverseLaguerreBoundarySemigroup η) ρ.toMeasure :=
    markovOnPathPast_of_finiteObservations F (finiteMatrixEmbeddedPathLaw_clusterPoint_markov_test η hC ν hρ)
  refine ⟨μ,hK.tendsto_nhds_of_unique_mapClusterPt hmem (fun ρ _ hρ => ?_),hStart hμ,hMarkov hμ⟩
  exact pathProbability_eq_of_markovOnPathPast F (hMarkov hρ) (hMarkov hμ) ((hStart hρ).trans (hStart hμ).symm)

end ISDE
