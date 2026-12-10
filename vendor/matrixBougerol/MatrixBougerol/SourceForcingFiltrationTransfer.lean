module

public import MatrixBougerol.SourceForcingReversal

/-! Genuine filtration independence of the literal matrix forcing integral.
Both filtrations must make the same Brownian family Brownian relative to
the past, and the same integrand adapted. Neither nesting nor moments occur. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal
open MatrixBougerol.HermitianForcingIntegral MatrixBougerol.MatrixItoProduct
open MatrixBougerol.MatrixInitialCoefficientItoSum MatrixBougerol.SourceForcingReversal
open MatrixBougerol.SourceForcingReversalBasic

namespace MatrixBougerol.SourceForcingFiltrationTransfer

variable {Ω n : Type*} [Fintype n] [DecidableEq n] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] {B : (n × n × Bool) → ℝ≥0 → Ω → ℝ}

theorem sourceForcingIntegral_filtration_independent
    (hB : ∀ a, IsBrownianReal (B a) P) (ℱ 𝒢 : Filtration ℝ≥0 mΩ)
    (hBa : ∀ a, StronglyAdapted ℱ (B a)) (hCa : ∀ a, StronglyAdapted 𝒢 (B a))
    (hind : ∀ a u v, u ≤ v → Indep
      (MeasurableSpace.comap (fun ω => B a v ω-B a u ω) inferInstance) (ℱ u) P)
    (hinc : ∀ a u v, u ≤ v → Indep
      (MeasurableSpace.comap (fun ω => B a v ω-B a u ω) inferInstance) (𝒢 u) P)
    (M : ℝ≥0 → Ω → Matrix n n ℂ) (μ : ℝ)
    (hMa : StronglyAdapted ℱ M) (hNa : StronglyAdapted 𝒢 M)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) :
    ∀ᵐ ω ∂P, ∀ T, sourceForcingIntegral hB ℱ hBa hind M μ hMa hMc T ω =
      sourceForcingIntegral hB 𝒢 hCa hinc M μ hNa hMc T ω := by
  let σ := fun a t ω => forcingDiffusion (M t ω) a
  have hσa a : StronglyAdapted ℱ (σ a) := fun t =>
    (continuous_forcingDiffusion a).comp_stronglyMeasurable (hMa t)
  have hτa a : StronglyAdapted 𝒢 (σ a) := fun t =>
    (continuous_forcingDiffusion a).comp_stronglyMeasurable (hNa t)
  have hσc a : ∀ᵐ ω ∂P, Continuous (fun t => σ a t ω) :=
    hMc.mono fun _ hc => (continuous_forcingDiffusion a).comp hc
  have hi a := matrixLocalIto_filtration_independent (hB a) ℱ 𝒢 (hBa a) (hCa a)
    (hind a) (hinc a) (σ a) (hσa a) (hτa a) (hσc a)
  have hf := sourceForcingIntegral_decomposition hB ℱ hBa hind M μ hMa hMc
  have hg := sourceForcingIntegral_decomposition hB 𝒢 hCa hinc M μ hNa hMc
  filter_upwards [ae_all_iff.mpr hi,hf,hg] with ω hi hf hg
  intro T
  rw [hf T,hg T,matrixItoSum_eq_sum hB ℱ hBa hind σ hσa hσc T ω,
    matrixItoSum_eq_sum hB 𝒢 hCa hinc σ hτa hσc T ω]
  congr 1
  exact Finset.sum_congr rfl fun a _ => hi a T

end MatrixBougerol.SourceForcingFiltrationTransfer
