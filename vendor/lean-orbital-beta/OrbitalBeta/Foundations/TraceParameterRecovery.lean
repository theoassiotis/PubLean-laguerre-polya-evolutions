module

public import OrbitalBeta.Foundations.OVSubsequence
public import OrbitalBeta.Foundations.DiagonalIdentifiability

/-! Parameter recovery for bounded-statistic row sequences from their
unnormalized independent-Gamma trace laws. No bottom orbital-law assertion. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace OrbitalBeta.Foundations
open Draft

lemma finiteDiagonalProbability_injective (t : PositiveTheta) :
    Function.Injective (fun ω : Omega => (finiteDiagonalLaw t ω).toProbabilityMeasure) := by
  intro ω η h
  apply finiteDiagonalLaw_injective t
  exact (Measure.toProbabilityMeasure_inj _ _).mp h

theorem ovLimit_of_bounded_statistics_of_diagonalLaw_convergence
    (t : PositiveTheta) (a : Draft.Array) (ω : Omega) {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ n, |gamma1At a n| ≤ C) (hd : ∀ n, deltaAt a n ≤ C^2)
    (hlaw : Tendsto (fun n => (finiteDiagonalLaw t (rowBoundary a n)).toProbabilityMeasure)
      atTop (𝓝 (finiteDiagonalLaw t ω).toProbabilityMeasure)) : OVLimit a ω := by
  have hmem : ∀ᶠ n in atTop, rowBoundary a n ∈ omegaBox C := by
    exact Eventually.of_forall fun n => by
      change |(rowBoundary a n).gamma1| ≤ C ∧ (rowBoundary a n).delta ≤ C^2
      rw [rowBoundary_gamma1, rowBoundary_delta]
      exact ⟨hg n,hd n⟩
  have ht : Tendsto (rowBoundary a) atTop (𝓝 ω) := by
    apply (isCompact_omegaBox hC).tendsto_nhds_of_unique_mapClusterPt hmem
    intro η _ hη
    apply finiteDiagonalProbability_injective t
    have hc := hη.continuousAt_comp (continuous_finiteDiagonalLaw t).continuousAt
    exact eq_of_nhds_neBot (hc.clusterPt.mono hlaw)
  apply ovLimit_iff_tendsto_statisticCoordinates.mpr
  simpa only [Function.comp_def, rowBoundary_coordinates] using
    continuous_deltaCoordinates.tendsto ω |>.comp ht

/-- The independent-Gamma scalar trace law determines O-V convergence when
the normalized first and second statistics are bounded. -/
theorem ovLimit_of_bounded_statistics_of_gammaTraceLaw_convergence
    (t : PositiveTheta) (a : Draft.Array) (ω : Omega) {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ n, |gamma1At a n| ≤ C) (hd : ∀ n, deltaAt a n ≤ C^2)
    (hlaw : Tendsto
      (fun n => ((gammaTraceNoise t).map (unnormalizedGammaTrace t (a n))).toProbabilityMeasure)
      atTop (𝓝 (finiteDiagonalLaw t ω).toProbabilityMeasure)) : OVLimit a ω := by
  apply ovLimit_of_bounded_statistics_of_diagonalLaw_convergence t a ω hC hg hd
  simpa only [unnormalizedGammaTrace_law] using hlaw

end OrbitalBeta.Foundations
