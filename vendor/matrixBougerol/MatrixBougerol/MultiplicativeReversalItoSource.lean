module

public import MatrixBougerol.MultiplicativeReversalItoSDE

/-! Literal source normalization and scaling adapters for matrix reversal. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory Matrix.Norms.L2Operator
open LaguerreGeneral.Internal
open MatrixBougerol.MatrixInitialCoefficientIto MatrixBougerol.MatrixInitialCoefficientItoSum
open MatrixBougerol.MultiplicativeReversalMesh MatrixBougerol.MultiplicativeReversalItoLimits
open MatrixBougerol.MultiplicativeCoordinates MatrixBougerol.JointSourceMatrices
open MatrixBougerol.VariationIto MatrixBougerol.JointInMeasureConvergence

namespace MatrixBougerol.MultiplicativeReversalIto

variable {Ω d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

omit [Fintype d] [DecidableEq d] in
lemma driverMatrix_smul (c : ℝ) (D : ι → Matrix d d ℂ) (B : ι → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : driverMatrix (fun a => c • D a) B t ω = c • driverMatrix D B t ω := by
  simp only [driverMatrix, Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ => smul_comm _ _ _

omit [DecidableEq d] in
lemma mixedSum_driverMatrix_smul (c : ℝ) (D : ι → Matrix d d ℂ)
    (B : ι → ℝ≥0 → Ω → ℝ) (M : ℝ≥0 → Ω → Matrix d d ℂ)
    (s u : ℝ≥0) (n : ℕ) (ω : Ω) :
    mixedSum (fun t => M t ω) (fun t => driverMatrix (fun a => c • D a) B t ω) s u n =
      c • mixedSum (fun t => M t ω) (fun t => driverMatrix D B t ω) s u n := by
  simp only [mixedSum, driverMatrix_smul, ← smul_sub, Matrix.mul_smul, Finset.smul_sum]

lemma mixedSum_measurable (M W : ℝ≥0 → Ω → Matrix d d ℂ)
    (hMm : ∀ t, Measurable (M t)) (hWm : ∀ t, Measurable (W t)) (s u : ℝ≥0) (n : ℕ) :
    Measurable (fun ω => mixedSum (fun t => M t ω) (fun t => W t ω) s u n) := by
  apply Finset.measurable_sum
  intro k hk
  exact ((hMm _).sub (hMm _)).mul ((hWm _).sub (hWm _))

lemma scaled_mixed_tendstoInMeasure (c : ℝ) (D : ι → Matrix d d ℂ)
    (B : ι → ℝ≥0 → Ω → ℝ) (M : ℝ≥0 → Ω → Matrix d d ℂ)
    (hBm : ∀ a t, Measurable (B a t)) (hMm : ∀ t, Measurable (M t)) (s u : ℝ≥0)
    (hQ : TendstoInMeasure P (fun n ω => mixedSum (fun t => M t ω)
      (fun t => driverMatrix D B t ω) s u n) atTop (fun _ => 0)) :
    TendstoInMeasure P (fun n ω => mixedSum (fun t => M t ω)
      (fun t => driverMatrix (fun a => c • D a) B t ω) s u n) atTop (fun _ => 0) := by
  have hWm (t : ℝ≥0) : Measurable (driverMatrix D B t) :=
    Finset.measurable_sum _ fun a _ => (hBm a t).smul measurable_const
  have h := continuous_comp_tendstoInMeasure _ _
    (fun n => (mixedSum_measurable M (driverMatrix D B) hMm hWm s u n).aestronglyMeasurable) hQ
    (fun A : Matrix d d ℂ => c • A) (continuous_id.const_smul c)
  simpa only [mixedSum_driverMatrix_smul, smul_zero] using h

/-- Literal source complex Brownian matrix, with real-coordinate variance 1. -/
lemma driverMatrix_directions (B : (d × d × Bool) → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    driverMatrix NoiseAlgebra.direction B t ω = matrixOfCoordinates (fun a => B a t ω) := by
  ext i j
  simp [driverMatrix, Fintype.sum_prod_type, NoiseAlgebra.direction,
    Matrix.sum_apply, Matrix.single, Complex.real_smul, matrixOfCoordinates]
  simp_rw [ite_and]
  simp only [Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const_zero]
  apply Complex.ext <;> simp [add_comm]

/-- Right multiplication by the scaled source directions is exactly the
source coefficient `M dW / sqrt 2`, preserving the multiplication side. -/
lemma source_rightCoefficient (M : ℝ≥0 → Ω → Matrix d d ℂ)
    (a : d × d × Bool) (t : ℝ≥0) (ω : Ω) :
    rightCoefficient (fun a => InverseAlgebra.noiseScale • NoiseAlgebra.direction a) M a t ω =
      forwardDiffusion a (M t ω) := by
  simp only [rightCoefficient, forwardDiffusion, Matrix.mul_smul]

/-- The actual normalized source integral is identified through genuine
canonical integrand equality, not by a formal differential substitution. -/
lemma source_rightIntegral_coordinates
    {B : (d × d × Bool) → ℝ≥0 → Ω → ℝ} (hB : ∀ a, IsBrownianReal (B a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω-B a s ω) inferInstance) (ℱ s) P)
    (M : ℝ≥0 → Ω → Matrix d d ℂ) (hMa : StronglyAdapted ℱ M)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) :
    ∀ᵐ ω ∂P, ∀ t r i j,
      entry r i j (rightIntegral hB ℱ hBa hind
        (fun a => InverseAlgebra.noiseScale • NoiseAlgebra.direction a) M hMa hMc t ω) =
      matrixIntegralValue B hB ℱ hBa hind forwardDiffusion continuous_forwardDiffusion M hMa hMc r i j t ω := by
  have h := coordinateItoSum_congr hB ℱ hBa hind
    (rightCoefficient (fun a => InverseAlgebra.noiseScale • NoiseAlgebra.direction a) M)
    (fun a t ω => forwardDiffusion a (M t ω))
    (rightCoefficient_adapted ℱ _ M hMa)
    (fun a t => (continuous_forwardDiffusion a).comp_stronglyMeasurable (hMa t))
    (rightCoefficient_continuous _ M hMc)
    (fun a => hMc.mono fun _ hc => (continuous_forwardDiffusion a).comp hc)
    (Eventually.of_forall fun ω t a => source_rightCoefficient M a t ω)
  filter_upwards [h] with ω hω
  intro t r i j
  cases r
  · exact hω t false i j
  · exact hω t true i j

/-- Source-normalized genuine reverse SDE in the exact native coordinate API.
The supplied forward equation is the actual source equation; the reverse
adaptation and vanishing forward mixed mesh remain explicit hypotheses.
The paper's factor `1 / sqrt 2` is retained by `forwardDiffusion` on both sides. -/
theorem source_multiplicative_reverse_sde
    (B : (d × d × Bool) → ℝ≥0 → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω-B a s ω) inferInstance) (ℱ s) P)
    (ν : ℝ) (M : ℝ≥0 → Ω → Matrix d d ℂ)
    (hMa : StronglyAdapted ℱ M) (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hMI : ∀ r i j t, (fun ω => MatrixItoProduct.matrixEntryCoordinate M r i j t ω-
      MatrixItoProduct.matrixEntryCoordinate M r i j 0 ω-
      ∫ v in Ioc (0:ℝ) (t:ℝ), MatrixItoProduct.matrixEntryCoordinate
        (fun v ω => ν • M v ω) r i j v.toNNReal ω) =ᵐ[P]
      matrixIntegralValue B hB ℱ hBa hind forwardDiffusion continuous_forwardDiffusion M hMa hMc r i j t)
    (C : Ω → Matrix d d ℂ) (T : ℝ≥0) (𝒢 : Filtration ℝ≥0 mΩ)
    (hRa : ∀ a, StronglyAdapted 𝒢 (ExtendedBrownianReversal.extendedReversal (B a) T))
    (hindR : ∀ a s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => ExtendedBrownianReversal.extendedReversal (B a) T t ω-
        ExtendedBrownianReversal.extendedReversal (B a) T s ω) inferInstance) (𝒢 s) P)
    (hNa : StronglyAdapted 𝒢 (reverseProcess C M T))
    (hQ : ∀ u ≤ T, TendstoInMeasure P (fun n ω => mixedSum (fun t => M t ω)
      (fun t => matrixOfCoordinates (fun a => B a t ω)) (T-u) u n) atTop (fun _ => 0)) :
    ∀ᵐ ω ∂P, ∀ u ≤ T, ∀ r i j,
      MatrixItoProduct.matrixEntryCoordinate (reverseProcess C M T) r i j u ω-
        MatrixItoProduct.matrixEntryCoordinate (reverseProcess C M T) r i j 0 ω-
        (∫ v in Ioc (0:ℝ) (u:ℝ), MatrixItoProduct.matrixEntryCoordinate
          (fun v ω => (-ν) • reverseProcess C M T v ω) r i j v.toNNReal ω) =
      matrixIntegralValue (fun a => ExtendedBrownianReversal.extendedReversal (B a) T)
        (fun a => ExtendedBrownianReversal.extendedReversal_isBrownianReal (hB a) T)
        𝒢 hRa hindR forwardDiffusion continuous_forwardDiffusion (reverseProcess C M T) hNa
        (reverseProcess_continuous C M hMc T) r i j u ω := by
  let D := fun a : d × d × Bool => InverseAlgebra.noiseScale • NoiseAlgebra.direction a
  have hsrc := source_rightIntegral_coordinates hB ℱ hBa hind M hMa hMc
  have hMI' (t : ℝ≥0) :
      (fun ω => M t ω-M 0 ω-MatrixInitialCoefficientItoSDE.matrixTimeIntegral (fun v ω => ν • M v ω) t ω) =ᵐ[P]
      rightIntegral hB ℱ hBa hind D M hMa hMc t := by
    filter_upwards [hsrc, ae_all_iff.mpr fun r => ae_all_iff.mpr fun i =>
      ae_all_iff.mpr fun j => hMI r i j t] with ω hs hm
    apply Matrix.ext
    intro i j
    apply Complex.ext
    · exact (hm false i j).trans (hs t false i j).symm
    · exact (hm true i j).trans (hs t true i j).symm
  have hQ' (u : ℝ≥0) (hu : u ≤ T) :
      TendstoInMeasure P (fun n ω => mixedSum (fun t => M t ω)
        (fun t => driverMatrix D B t ω) (T-u) u n) atTop (fun _ => 0) := by
    apply scaled_mixed_tendstoInMeasure InverseAlgebra.noiseScale NoiseAlgebra.direction B M
      (fun a t => ((hBa a t).mono (ℱ.le t)).measurable)
      (fun t => ((hMa t).mono (ℱ.le t)).measurable) (T-u) u
    simpa only [driverMatrix_directions] using hQ u hu
  have hrev := multiplicative_reverse_sde hB ℱ hBa hind D ν M hMa hMc hMI' C T 𝒢 hRa hindR hNa hQ'
  have hsourceR := source_rightIntegral_coordinates
    (fun a => ExtendedBrownianReversal.extendedReversal_isBrownianReal (hB a) T)
    𝒢 hRa hindR (reverseProcess C M T) hNa (reverseProcess_continuous C M hMc T)
  filter_upwards [hrev,hsourceR] with ω he hs
  intro u hu r i j
  have hv := congrArg (entry r i j) (he u hu)
  rw [hs u r i j] at hv
  cases r <;> exact hv

end MatrixBougerol.MultiplicativeReversalIto
