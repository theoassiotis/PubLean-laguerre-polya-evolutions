import ISDE.Intertwiners.PhysicalBoundaryPointLaws
import ISDE.Intertwiners.WeakKernelLimit
import ISDE.Finite.MatrixGramInvariance

/-! Continuous strong Markov realization of the positive boundary
semigroup and convergence from varying finite initial laws, conditional
on the finite graph-norm cores of Proposition 3.7. -/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ProbabilityTheory Topology ZeroAtInfty

namespace ISDE

open ISDE.Finite

variable (η : ℝ) (hC : ∀ n, IsGeneratorCore (isFeller_finiteMatrixEigenvalueSemigroup η (n+1)).operator
  (finiteSymmetricCoreTests (n+1)))

/-- The measurable kernel of the continuous boundary point laws. -/
noncomputable def inverseLaguerreBoundaryPathKernel : Kernel OmegaPlus (Path OmegaPlus) :=
  weakKernelLimit (finiteBoundaryApproxPathKernel η) (isMarkovKernel_finiteBoundaryApproxPathKernel η)
    (inverseLaguerreBoundaryPointPath η hC) fun a => (inverseLaguerreBoundaryPointPath_spec η hC a).1

theorem inverseLaguerreBoundaryPathKernel_apply (a : OmegaPlus) :
    inverseLaguerreBoundaryPathKernel η hC a = (inverseLaguerreBoundaryPointPath η hC a).toMeasure := rfl

instance isMarkovKernel_inverseLaguerreBoundaryPathKernel :
    IsMarkovKernel (inverseLaguerreBoundaryPathKernel η hC) where
  isProbabilityMeasure a := (inverseLaguerreBoundaryPointPath η hC a).property

theorem inverseLaguerreBoundaryPathKernel_markovOnPathPast (a : OmegaPlus) :
    MarkovOnPathPast (inverseLaguerreBoundarySemigroup η) (inverseLaguerreBoundaryPathKernel η hC a) :=
  (inverseLaguerreBoundaryPointPath_spec η hC a).2.2

/-- Realization in the canonical continuous path space with its stopped
natural filtration, for every enhanced initial probability law. -/
noncomputable def inverseLaguerreBoundaryPathFamily : PathFamily (inverseLaguerreBoundarySemigroup η) where
  kernel := inverseLaguerreBoundaryPathKernel η hC
  markov := inferInstance
  starts a := congrArg ProbabilityMeasure.toMeasure (inverseLaguerreBoundaryPointPath_spec η hC a).2.1
  strongMarkov ν := by
    have hM := MarkovOnPathPast.mix (inverseLaguerreBoundaryPathKernel η hC) ν.toMeasure
      (inverseLaguerreBoundaryPathKernel_markovOnPathPast η hC)
    exact hM.strongMarkov (isFeller_inverseLaguerreBoundarySemigroup η).continuous_integral_bounded_continuous

theorem inverseLaguerreBoundaryPathLaw_markovOnPathPast (ν : ProbabilityMeasure OmegaPlus) :
    MarkovOnPathPast (inverseLaguerreBoundarySemigroup η)
      (pathLaw (inverseLaguerreBoundaryPathFamily η hC) ν).toMeasure :=
  MarkovOnPathPast.mix (inverseLaguerreBoundaryPathKernel η hC) ν.toMeasure
    (inverseLaguerreBoundaryPathKernel_markovOnPathPast η hC)

/-- Weak convergence in the topology of locally uniform continuous paths,
with varying initial laws, for the physical finite spectral processes. -/
theorem tendsto_finiteMatrixEmbeddedPathLaw_to_boundaryPath
    (ν : ∀ n, ProbabilityMeasure (WFin (n+1))) {νLim : ProbabilityMeasure OmegaPlus}
    (hν : Tendsto (fun n => (ν n).map embedUnscaled) atTop (𝓝 νLim)) :
    Tendsto (fun n => finiteMatrixEmbeddedPathLaw η n (ν n)) atTop
      (𝓝 (pathLaw (inverseLaguerreBoundaryPathFamily η hC) νLim)) := by
  obtain ⟨μ,hlim,hStart,hM⟩ := exists_inverseLaguerre_pathLimit_of_finite_symmetric_core η hC ν hν
  have he : μ = pathLaw (inverseLaguerreBoundaryPathFamily η hC) νLim :=
    pathProbability_eq_of_markovOnPathPast (isFeller_inverseLaguerreBoundarySemigroup η) hM
      (inverseLaguerreBoundaryPathLaw_markovOnPathPast η hC νLim)
      (hStart.trans (timeLaw_zero_of_pathLaw (inverseLaguerreBoundaryPathFamily η hC) νLim).symm)
  exact he ▸ hlim

private theorem pathLaw_diracProba {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] [MetrizableSpace E] [SecondCountableTopology E] {P : MarkovSemigroup E}
    (Q : PathFamily P) (x : E) : pathLaw Q (diracProba x) = pointLaw Q x := by
  apply ProbabilityMeasure.toMeasure_injective
  exact Measure.dirac_bind Q.kernel.measurable x

/-- The deterministic-start weak convergence with the physical finite
spectral process on the unscaled chamber. -/
theorem tendsto_finiteMatrixEmbedded_pointLaws_to_boundaryPath (a : OmegaPlus)
    (x : ∀ n, WFin (n+1)) (hx : Tendsto (fun n => embedUnscaled (x n)) atTop (𝓝 a)) :
    Tendsto (fun n => (pointLaw (finiteMatrixSpectralPathFamily η (n+1)) (x n)).map embedUnscaledPath)
      atTop (𝓝 (pointLaw (inverseLaguerreBoundaryPathFamily η hC) a)) := by
  have hν : Tendsto (fun n => (diracProba (x n)).map embedUnscaled) atTop (𝓝 (diracProba a)) := by
    simp_rw [diracProba_map_of_measurable embedUnscaled continuous_embedUnscaled.measurable]
    exact (continuous_diracProba.tendsto a).comp hx
  have hc := tendsto_finiteMatrixEmbeddedPathLaw_to_boundaryPath η hC _ hν
  simpa only [finiteMatrixEmbeddedPathLaw, pathLaw_diracProba] using hc

theorem timeLaw_inverseLaguerreBoundaryPathLaw (ν : ProbabilityMeasure OmegaPlus) (t : Time) :
    timeLaw (pathLaw (inverseLaguerreBoundaryPathFamily η hC) ν) t =
      (inverseLaguerreBoundarySemigroup η).lawAfter ν t := by
  apply ProbabilityMeasure.toMeasure_injective
  have h := inverseLaguerreBoundaryPathLaw_markovOnPathPast η hC ν 0 t univ MeasurableSet.univ
  rw [Measure.restrict_univ, zero_add] at h
  have h₀ : (pathLaw (inverseLaguerreBoundaryPathFamily η hC) ν).toMeasure.map (fun p : Path OmegaPlus => p 0) = ν.toMeasure :=
    congrArg ProbabilityMeasure.toMeasure (timeLaw_zero_of_pathLaw (inverseLaguerreBoundaryPathFamily η hC) ν)
  rw [h₀] at h
  exact h

/-- Attraction of every enhanced initial law on the continuous boundary
family to the half-Gram equilibrium. -/
theorem tendsto_timeLaw_inverseLaguerreBoundaryPathLaw_halfGram (hη : -1 < η) (ν : ProbabilityMeasure OmegaPlus) :
    Tendsto (fun t => timeLaw (pathLaw (inverseLaguerreBoundaryPathFamily η hC) ν) t) atTop
      (𝓝 (inverseLaguerreBoundaryHalfGramEquilibrium η hη)) := by
  simp_rw [timeLaw_inverseLaguerreBoundaryPathLaw]
  exact inverseLaguerreBoundarySemigroup_lawAfter_tendsto_halfGramEquilibrium η hη ν

end ISDE
