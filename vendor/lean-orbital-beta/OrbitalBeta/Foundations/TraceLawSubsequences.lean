module

public import OrbitalBeta.Foundations.WeightedTraceRatio

/-! Cofinal trace-law limits preserve the original row sizes. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace OrbitalBeta.Foundations
open Draft
set_option backward.isDefEq.respectTransparency false

theorem tendsto_unnormalizedGammaTraceLaw_of_rowBoundary_subsequence
    {a : Array} {ω : Omega} (t : PositiveTheta) {φ : ℕ → ℕ}
    (hΩ : Tendsto (fun n => rowBoundary a (φ n)) atTop (𝓝 ω)) :
    Tendsto (fun n => ((gammaTraceNoise t).map (unnormalizedGammaTrace t (a (φ n)))).toProbabilityMeasure)
      atTop (𝓝 (finiteDiagonalLaw t ω).toProbabilityMeasure) := by
  simpa only [Function.comp_def, unnormalizedGammaTrace_law] using
    (continuous_finiteDiagonalLaw t).continuousAt.tendsto.comp hΩ

theorem tendstoInDistribution_normalizedGammaTrace_of_rowBoundary_subsequence
    {a : Array} {ω : Omega} (t : PositiveTheta) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop)
    (hΩ : Tendsto (fun n => rowBoundary a (φ n)) atTop (𝓝 ω)) :
    TendstoInDistribution (fun n => normalizedGammaTrace t (a (φ n))) atTop
      (seriesValue ω) (fun _ => gammaTraceNoise t) (seriesInputLaw t ω) := by
  have hnum : TendstoInDistribution (fun n => unnormalizedGammaTrace t (a (φ n))) atTop
      (seriesValue ω) (fun _ => gammaTraceNoise t) (seriesInputLaw t ω) :=
    ⟨fun n => (measurable_unnormalizedGammaTrace t (a (φ n))).aemeasurable,
      (measurable_seriesValue ω).aemeasurable,
      tendsto_unnormalizedGammaTraceLaw_of_rowBoundary_subsequence t hΩ⟩
  exact tendstoInDistribution_div_of_tendstoInMeasure_one hnum
    ((tendstoInMeasure_gammaAverage t).comp hφ)
    (fun n => (measurable_gammaAverage t (φ n+1)).aemeasurable)

theorem tendsto_weightedTraceLaw_of_rowBoundary_subsequence
    {a : Array} {ω : Omega} (t : PositiveTheta) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop)
    (hΩ : Tendsto (fun n => rowBoundary a (φ n)) atTop (𝓝 ω)) :
    Tendsto (fun n => ((dirichletWeights (φ n+1) t).map (weightedTrace (a (φ n)).val)).toProbabilityMeasure)
      atTop (𝓝 (finiteDiagonalLaw t ω).toProbabilityMeasure) := by
  have h := (tendstoInDistribution_normalizedGammaTrace_of_rowBoundary_subsequence t hφ hΩ).tendsto
  simpa only [normalizedGammaTrace_law t (Nat.succ_pos _), finiteDiagonalLaw,
    Measure.toProbabilityMeasure] using h

end OrbitalBeta.Foundations
