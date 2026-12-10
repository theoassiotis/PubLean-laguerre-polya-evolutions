module

public import OrbitalBeta.Foundations.TraceLawSubsequences
public import OrbitalBeta.Foundations.TraceParameterRecovery
public import OrbitalBeta.Foundations.WeakLawTightness
public import OrbitalBeta.Foundations.WeightedTraceTightness

/-! Scalar necessity from the actual Dirichlet weighted-trace laws.
No identification with an orbital bottom marginal is asserted. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace OrbitalBeta.Foundations
open Draft
set_option backward.isDefEq.respectTransparency false

theorem exists_ovLimit_of_bounded_statistics_of_weightedTraceLaw_convergence
    (t : PositiveTheta) (a : Array) (μ : ProbabilityMeasure ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ n, |gamma1At a n| ≤ C) (hd : ∀ n, deltaAt a n ≤ C^2)
    (hlaw : Tendsto (fun n => ((dirichletWeights (n+1) t).map (weightedTrace (a n).val)).toProbabilityMeasure)
      atTop (𝓝 μ)) :
    ∃ ω : Omega, OVLimit a ω ∧ μ = (finiteDiagonalLaw t ω).toProbabilityMeasure := by
  have hrow (n : ℕ) : rowBoundary a n ∈ omegaBox C := by
    change |(rowBoundary a n).gamma1| ≤ C ∧ (rowBoundary a n).delta ≤ C^2
    rw [rowBoundary_gamma1, rowBoundary_delta]
    exact ⟨hg n,hd n⟩
  obtain ⟨ω,hω,φ,hφ,hΩ⟩ := (isCompact_omegaBox hC).tendsto_subseq hrow
  have hμω : μ = (finiteDiagonalLaw t ω).toProbabilityMeasure := by
    apply tendsto_nhds_unique (hlaw.comp hφ.tendsto_atTop)
    exact tendsto_weightedTraceLaw_of_rowBoundary_subsequence t hφ.tendsto_atTop hΩ
  refine ⟨ω, ?_, hμω⟩
  have hfull : Tendsto (rowBoundary a) atTop (𝓝 ω) := by
    apply (isCompact_omegaBox hC).tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hrow)
    intro η _ hη
    obtain ⟨ψ,hψ,hηψ⟩ := hη.tendsto_subseq
    have hμη : μ = (finiteDiagonalLaw t η).toProbabilityMeasure := by
      apply tendsto_nhds_unique (hlaw.comp hψ.tendsto_atTop)
      exact tendsto_weightedTraceLaw_of_rowBoundary_subsequence t hψ.tendsto_atTop hηψ
    exact finiteDiagonalProbability_injective t (hμη.symm.trans hμω)
  apply ovLimit_iff_tendsto_statisticCoordinates.mpr
  simpa only [Function.comp_def, rowBoundary_coordinates] using
    continuous_deltaCoordinates.tendsto ω |>.comp hfull

theorem exists_ovLimit_of_weightedTraceLaw_convergence
    (t : PositiveTheta) (a : Array) (μ : ProbabilityMeasure ℝ)
    (hlaw : Tendsto (fun n => ((dirichletWeights (n+1) t).map (weightedTrace (a n).val)).toProbabilityMeasure)
      atTop (𝓝 μ)) :
    ∃ ω : Omega, OVLimit a ω ∧ μ = (finiteDiagonalLaw t ω).toProbabilityMeasure := by
  have htight : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ n,
      ((dirichletWeights (n+1) t).map (weightedTrace (a n).val))
        {x : ℝ | R < |x|} < ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨R,_,hR⟩ := uniform_abs_tails_of_probabilityMeasure_tendsto hlaw ε hε
    exact ⟨R, fun n => by simpa only [Measure.coe_toProbabilityMeasure] using hR n⟩
  obtain ⟨C,hC,hbounds⟩ := uniform_rowStatistics_bound_of_weightedTrace_tight a t htight
  exact exists_ovLimit_of_bounded_statistics_of_weightedTraceLaw_convergence t a μ hC
    (fun n => (hbounds n).1) (fun n => (hbounds n).2) hlaw

theorem ovLimit_iff_tendsto_weightedTraceLaw (t : PositiveTheta) (a : Array) (ω : Omega) :
    OVLimit a ω ↔
      Tendsto (fun n => ((dirichletWeights (n+1) t).map (weightedTrace (a n).val)).toProbabilityMeasure)
        atTop (𝓝 (finiteDiagonalLaw t ω).toProbabilityMeasure) := by
  constructor
  · exact tendsto_weightedTraceLaw_of_ovLimit t
  · intro h
    obtain ⟨η,hη,hLaw⟩ := exists_ovLimit_of_weightedTraceLaw_convergence t a
      (finiteDiagonalLaw t ω).toProbabilityMeasure h
    have hηω : η=ω := finiteDiagonalProbability_injective t hLaw.symm
    simpa only [hηω] using hη

end OrbitalBeta.Foundations
