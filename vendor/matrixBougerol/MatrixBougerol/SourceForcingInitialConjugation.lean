module

public import MatrixBougerol.SourceForcingReversal
public import MatrixBougerol.SourceForcingReversalNoise

/-! Initially measurable random matrix conjugations of the actual forcing
integral. No moment, amplitude, invertibility or independence assumption on
the initial coefficient is required. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal
open MatrixBougerol.HermitianForcingIntegral MatrixBougerol.MatrixItoProduct
open MatrixBougerol.MatrixInitialCoefficientIto MatrixBougerol.VariationIto
open MatrixBougerol.MatrixInitialCoefficientItoSum MatrixBougerol.MatrixInitialCoefficientItoSDE
open MatrixBougerol.SourceForcingReversal MatrixBougerol.SourceForcingReversalNoise
open MatrixBougerol.ForcingDriftReversal MatrixBougerol.JointSourceMatrices

namespace MatrixBougerol.SourceForcingInitialConjugation

variable {Ω n : Type*} [Fintype n] [DecidableEq n] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] {B : (n × n × Bool) → ℝ≥0 → Ω → ℝ}

omit [DecidableEq n] in
theorem matrixItoSum_indistinguishable
    {ι : Type*} [Fintype ι] {D : ι → ℝ≥0 → Ω → ℝ}
    (hD : ∀ a, IsBrownianReal (D a) P) (ℱ : Filtration ℝ≥0 mΩ)
    (hDa : ∀ a, StronglyAdapted ℱ (D a))
    (hind : ∀ a u v, u ≤ v → Indep
      (MeasurableSpace.comap (fun ω => D a v ω-D a u ω) inferInstance) (ℱ u) P)
    (σ τ : ι → ℝ≥0 → Ω → Matrix n n ℂ)
    (hσa : ∀ a, StronglyAdapted ℱ (σ a)) (hτa : ∀ a, StronglyAdapted ℱ (τ a))
    (hσc : ∀ a, ∀ᵐ ω ∂P, Continuous (fun t => σ a t ω))
    (hτc : ∀ a, ∀ᵐ ω ∂P, Continuous (fun t => τ a t ω))
    (he : ∀ᵐ ω ∂P, ∀ t a, σ a t ω=τ a t ω) :
    ∀ᵐ ω ∂P, ∀ T, matrixItoSum hD ℱ hDa hind σ hσa hσc T ω =
      matrixItoSum hD ℱ hDa hind τ hτa hτc T ω := by
  have hi := coordinateItoSum_congr hD ℱ hDa hind σ τ hσa hτa hσc hτc he
  filter_upwards [hi] with ω hi
  intro T
  apply Matrix.ext
  intro i j
  exact Complex.ext (hi T false i j) (hi T true i j)

/-- Initial random conjugation pulls through the actual forcing integral on
one event for all times, with the original drift parameter unchanged. -/
theorem sourceForcingIntegral_initial_conjugation
    (hB : ∀ a, IsBrownianReal (B a) P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a u v, u ≤ v → Indep
      (MeasurableSpace.comap (fun ω => B a v ω-B a u ω) inferInstance) (ℱ u) P)
    (C : Ω → Matrix n n ℂ) (hC : StronglyMeasurable[ℱ 0] C)
    (M : ℝ≥0 → Ω → Matrix n n ℂ) (μ : ℝ) (hMa : StronglyAdapted ℱ M)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) :
    ∀ᵐ ω ∂P, ∀ T,
      sourceForcingIntegral hB ℱ hBa hind (fun t ω => C ω*M t ω) μ
        (left_adapted ℱ C hC M hMa) (left_continuous C M hMc) T ω =
      C ω*sourceForcingIntegral hB ℱ hBa hind M μ hMa hMc T ω*(C ω)ᴴ := by
  let CM := fun t ω => C ω*M t ω
  have hCMa := left_adapted ℱ C hC M hMa
  have hCMc := left_continuous C M hMc
  have hCd : StronglyMeasurable[ℱ 0] (fun ω => (C ω)ᴴ) :=
    continuous_adjoint.comp_stronglyMeasurable hC
  let σ := fun a t ω => forcingDiffusion (M t ω) a
  have hσa a : StronglyAdapted ℱ (σ a) := fun t =>
    (continuous_forcingDiffusion a).comp_stronglyMeasurable (hMa t)
  have hσc a : ∀ᵐ ω ∂P, Continuous (fun t => σ a t ω) :=
    hMc.mono fun _ hc => (continuous_forcingDiffusion a).comp hc
  let τ := fun a t ω => C ω*σ a t ω*(C ω)ᴴ
  have hτa a : StronglyAdapted ℱ (τ a) :=
    right_adapted ℱ _ hCd _ (left_adapted ℱ C hC _ (hσa a))
  have hτc a : ∀ᵐ ω ∂P, Continuous (fun t => τ a t ω) :=
    right_continuous _ _ (left_continuous C _ (hσc a))
  let η := fun a t ω => forcingDiffusion (CM t ω) a
  have hηa a : StronglyAdapted ℱ (η a) := fun t =>
    (continuous_forcingDiffusion a).comp_stronglyMeasurable (hCMa t)
  have hηc a : ∀ᵐ ω ∂P, Continuous (fun t => η a t ω) :=
    hCMc.mono fun _ hc => (continuous_forcingDiffusion a).comp hc
  have he := matrixItoSum_indistinguishable hB ℱ hBa hind τ η hτa hηa hτc hηc
    (Eventually.of_forall fun ω t a => (forcingDiffusion_conjugation (C ω) (M t ω) a).symm)
  have hi := matrixItoSum_initial_two_sided hB ℱ hBa hind C (fun ω => (C ω)ᴴ) hC hCd σ hσa hσc
  have hd := matrixTimeIntegral_initial_two_sided C (fun ω => (C ω)ᴴ)
    (fun t ω => forcingDrift μ (M t ω)) (hMc.mono fun _ hc => (continuous_forcingDrift μ).comp hc)
  have hb : (fun t ω => C ω*forcingDrift μ (M t ω)*(C ω)ᴴ) =
      (fun t ω => forcingDrift μ (CM t ω)) := by
    funext t ω
    exact forcingDrift_conjugation μ (C ω) (M t ω)
  rw [hb] at hd
  have hf := sourceForcingIntegral_decomposition hB ℱ hBa hind M μ hMa hMc
  have hfc := sourceForcingIntegral_decomposition hB ℱ hBa hind CM μ hCMa hCMc
  filter_upwards [he,hi,hd,hf,hfc] with ω he hi hd hf hfc
  intro T
  rw [hfc T,hf T,← he T,hi T,hd T,Matrix.mul_add,Matrix.add_mul]

end MatrixBougerol.SourceForcingInitialConjugation
