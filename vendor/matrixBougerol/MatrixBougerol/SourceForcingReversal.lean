module

public import MatrixBougerol.SourceForcingReversalNoise
public import MatrixBougerol.MatrixInitialCoefficientItoSum
public import MatrixBougerol.MatrixInitialCoefficientItoSDE
public import MatrixBougerol.ForcingDriftReversal
public import MatrixBougerol.VariationProcess

/-! Literal finite-time variation forcing reversal. The original terminal
inverse is moved through canonical integrals only in a genuine independent
initial enlargement; noise sign and ordinary drift are both retained. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal
open MatrixBougerol.MatrixInitialCoefficientIto MatrixBougerol.MatrixItoProduct
open MatrixBougerol.MatrixInitialCoefficientItoSum MatrixBougerol.MatrixInitialCoefficientItoSDE
open MatrixBougerol.HermitianForcingIntegral MatrixBougerol.VariationProcess
open MatrixBougerol.SourceForcingReversalNoise MatrixBougerol.SourceForcingReversalModels
open MatrixBougerol.FiniteBrownianFiltration MatrixBougerol.ForcingDriftReversal
open MatrixBougerol.MultiplicativeReverseAdaptation

namespace MatrixBougerol.SourceForcingReversal

variable {Ω n : Type*} [Fintype n] [DecidableEq n] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {B W : (n × n × Bool) → ℝ≥0 → Ω → ℝ}

theorem sourceForcingIntegral_decomposition
    (hB : ∀ a, IsBrownianReal (B a) P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω-B a s ω) inferInstance) (ℱ s) P)
    (M : ℝ≥0 → Ω → Matrix n n ℂ) (μ : ℝ) (hMa : StronglyAdapted ℱ M)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) :
    ∀ᵐ ω ∂P, ∀ T, sourceForcingIntegral hB ℱ hBa hind M μ hMa hMc T ω =
      matrixItoSum hB ℱ hBa hind (fun a u ω => forcingDiffusion (M u ω) a)
        (fun a u => (continuous_forcingDiffusion a).comp_stronglyMeasurable (hMa u))
        (fun a => hMc.mono fun _ hc => (continuous_forcingDiffusion a).comp hc) T ω +
      matrixTimeIntegral (fun u ω => forcingDrift μ (M u ω)) T ω := by
  have he := forcingIntegral_coordinate_eq hB ℱ hBa hind
    (fun a u ω => forcingDiffusion (M u ω) a) (fun u ω => forcingDrift μ (M u ω))
    (fun a u => (continuous_forcingDiffusion a).comp_stronglyMeasurable (hMa u))
    (fun u => (continuous_forcingDrift μ).comp_stronglyMeasurable (hMa u))
    (fun a => hMc.mono fun _ hc => (continuous_forcingDiffusion a).comp hc)
    (hMc.mono fun _ hc => (continuous_forcingDrift μ).comp hc)
  filter_upwards [he] with ω he
  intro T
  apply Matrix.ext
  intro i k
  apply Complex.ext
  · exact he T false i k
  · exact he T true i k

/-- Actual reversal of the literal zero-initial variation formula, in the
derived per-B-coordinate/full-W initial enlargements. This is a genuine
calculus identity; no multiplicative reversal law is a premise. -/
theorem variation_terminal_reversal
    (hB : ∀ a, IsBrownianReal (B a) P) (hW : IsGaussianProcess (driver W) P)
    (mB : ∀ a t, Measurable (B a t)) (mW : ∀ a t, Measurable (W a t))
    (hBW : ∀ a, IndepFun (fun ω t => B a t ω) (fun ω p => driver W p ω) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω-B a s ω) inferInstance) (ℱ s) P)
    (M K : ℝ≥0 → Ω → Matrix n n ℂ) (μ : ℝ) (hMa : StronglyAdapted ℱ M)
    (hMW : StronglyAdapted (naturalFiltration mW) M) (hKW : StronglyAdapted (naturalFiltration mW) K)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (T : ℝ≥0) :
    variationProcess hB ℱ hBa hind M μ hMa hMc 0 K T =ᵐ[P] fun ω =>
      reversedNoise hB hW mB mW hBW M K hMW hKW hMc T T ω +
      matrixTimeIntegral (fun u ω => forcingDrift μ (reverseMultiplicative M K T u ω)) T ω := by
  have hn a := forcing_noise_terminal_reversal hB hW mB mW hBW M K hMW hKW hMc ℱ hBa hind hMa T a
  have hd := forcingDrift_reverseMultiplicative μ M K hMc T
  filter_upwards [sourceForcingIntegral_decomposition hB ℱ hBa hind M μ hMa hMc,
    ae_all_iff.mpr hn,hd] with ω hforcing hn hd
  have hsum := matrixItoSum_eq_sum hB ℱ hBa hind (fun a u ω => forcingDiffusion (M u ω) a)
    (fun a u => (continuous_forcingDiffusion a).comp_stronglyMeasurable (hMa u))
    (fun a => hMc.mono fun _ hc => (continuous_forcingDiffusion a).comp hc) T ω
  change K T ω*(0+sourceForcingIntegral hB ℱ hBa hind M μ hMa hMc T ω)*(K T ω)ᴴ = _
  rw [zero_add,hforcing T,hsum,Matrix.mul_add,Matrix.add_mul,Finset.mul_sum,Finset.sum_mul,hd]
  congr 1
  exact Finset.sum_congr rfl fun a _ => hn a

end MatrixBougerol.SourceForcingReversal
