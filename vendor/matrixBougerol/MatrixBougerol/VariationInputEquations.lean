module

public import MatrixBougerol.MatrixNoiseEmbedding
public import MatrixBougerol.JointSourceMatrices
public import MatrixBougerol.VariationProcess
public import MatrixBougerol.VariationIto

/-! Actual restricted-driver residuals transported to the common driver
equations needed by the two variation-of-constants Itô products. -/

@[expose] public section

open Set MeasureTheory ProbabilityTheory Matrix Filter
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal
open MatrixBougerol.MatrixItoProduct MatrixBougerol.MatrixProcessItoProduct
open MatrixBougerol.MatrixNoiseEmbedding MatrixBougerol.JointSourceMatrices
open MatrixBougerol.VariationCoefficients MatrixBougerol.VariationRegularity
open MatrixBougerol.VariationProcess MatrixBougerol.VariationIto
open MatrixBougerol.HermitianForcingIntegral

namespace MatrixBougerol.VariationInputEquations

variable {Ω n : Type*} {mΩ : MeasurableSpace Ω} [Fintype n] [DecidableEq n]
  {P : Measure Ω} [IsProbabilityMeasure P]
  (B : (Bool × (n × n × Bool)) → ℝ≥0 → Ω → ℝ)
  (hB : ∀ j, IsBrownianReal (B j) P) (ℱ : Filtration ℝ≥0 mΩ)
  (hBa : ∀ j, StronglyAdapted ℱ (B j))
  (hind : ∀ j s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)

/-- The genuine inverse SDE driven by the true block is its common-driver
canonical SDE with the literal source inverse coefficient. -/
theorem inverse_common_residual (ν : ℝ) (K : ℝ≥0 → Ω → Matrix n n ℂ)
    (hKa : StronglyAdapted ℱ K) (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (hKres : ∀ r i k S, (fun ω => matrixEntryCoordinate K r i k S ω -
      matrixEntryCoordinate K r i k 0 ω - ∫ u in Ioc (0 : ℝ) (S : ℝ),
        matrixEntryCoordinate (fun t ω => (-ν) • K t ω) r i k u.toNNReal ω) =ᵐ[P]
      matrixIntegralValue (fun j => B (true,j)) (fun j => hB (true,j)) ℱ
        (fun j => hBa (true,j)) (fun j => hind (true,j)) inverseDiffusion
        continuous_inverseDiffusion K hKa hKc r i k S) :
    ∀ r i k S, (fun ω => matrixEntryCoordinate K r i k S ω -
      matrixEntryCoordinate K r i k 0 ω - ∫ u in Ioc (0 : ℝ) (S : ℝ),
        matrixEntryCoordinate (fun t ω => (-ν) • K t ω) r i k u.toNNReal ω) =ᵐ[P]
      coordinateItoSum hB ℱ hBa hind (fun q t ω => inverseCoefficient (K t ω) q)
        (fun q t => (continuous_inverseCoefficient q).comp_stronglyMeasurable (hKa t))
        (fun q => hKc.mono fun _ hc => (continuous_inverseCoefficient q).comp hc) r i k S := by
  let σ := fun j t ω => inverseDiffusion j (K t ω)
  have hσa j : StronglyAdapted ℱ (σ j) :=
    fun t => (continuous_inverseDiffusion j).comp_stronglyMeasurable (hKa t)
  have hσc j : ∀ᵐ ω ∂P, Continuous (fun t => σ j t ω) :=
    hKc.mono fun _ hc => (continuous_inverseDiffusion j).comp hc
  have ht := tagged_matrix_sde B hB ℱ hBa hind true σ hσa hσc K
    (fun t ω => (-ν) • K t ω) (by
      intro r i k S
      have hr := hKres r i k S
      unfold matrixIntegralValue at hr
      exact hr)
  have he : taggedMatrixCoeff true σ = (fun q t ω => inverseCoefficient (K t ω) q) := by
    funext q t ω
    rcases q with ⟨b,j⟩
    cases b <;> rfl
  have hc := coordinateItoSum_congr hB ℱ hBa hind (taggedMatrixCoeff true σ)
    (fun q t ω => inverseCoefficient (K t ω) q)
    (taggedMatrixCoeff_adapted ℱ true σ hσa)
    (fun q t => (continuous_inverseCoefficient q).comp_stronglyMeasurable (hKa t))
    (taggedMatrixCoeff_continuous true σ hσc)
    (fun q => hKc.mono fun _ hk => (continuous_inverseCoefficient q).comp hk)
    (Eventually.of_forall fun ω t q => congrFun (congrFun (congrFun he q) t) ω)
  intro r i k S
  exact (ht r i k S).trans (hc.mono fun _ h => h S r i k)

/-- The genuine inverse-adjoint equation uses the same true driver block;
after zero extension its coefficient is the literal inverse-adjoint one. -/
theorem inverseAdjoint_common_residual (ν : ℝ) (K : ℝ≥0 → Ω → Matrix n n ℂ)
    (hKa : StronglyAdapted ℱ K) (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (hKres : ∀ r i k S, (fun ω =>
      matrixEntryCoordinate (fun t ω => (K t ω)ᴴ) r i k S ω -
      matrixEntryCoordinate (fun t ω => (K t ω)ᴴ) r i k 0 ω -
      ∫ u in Ioc (0 : ℝ) (S : ℝ),
        matrixEntryCoordinate (fun t ω => (-ν) • (K t ω)ᴴ) r i k u.toNNReal ω) =ᵐ[P]
      matrixIntegralValue (fun j => B (true,j)) (fun j => hB (true,j)) ℱ
        (fun j => hBa (true,j)) (fun j => hind (true,j)) adjointInverseDiffusion
        continuous_adjointInverseDiffusion (fun t ω => (K t ω)ᴴ)
        (fun t => continuous_id.matrix_conjTranspose.comp_stronglyMeasurable (hKa t))
        (hKc.mono fun _ hc => hc.matrix_conjTranspose) r i k S) :
    ∀ r i k S, (fun ω => matrixEntryCoordinate (fun t ω => (K t ω)ᴴ) r i k S ω -
      matrixEntryCoordinate (fun t ω => (K t ω)ᴴ) r i k 0 ω -
      ∫ u in Ioc (0 : ℝ) (S : ℝ),
        matrixEntryCoordinate (fun t ω => (-ν) • (K t ω)ᴴ) r i k u.toNNReal ω) =ᵐ[P]
      coordinateItoSum hB ℱ hBa hind (fun q t ω => inverseAdjointCoefficient (K t ω) q)
        (fun q t => (continuous_inverseAdjointCoefficient q).comp_stronglyMeasurable (hKa t))
        (fun q => hKc.mono fun _ hc => (continuous_inverseAdjointCoefficient q).comp hc) r i k S := by
  let σ := fun j t ω => adjointInverseDiffusion j (K t ω)ᴴ
  have hσa j : StronglyAdapted ℱ (σ j) :=
    fun t => ((continuous_adjointInverseDiffusion j).comp
      continuous_id.matrix_conjTranspose).comp_stronglyMeasurable (hKa t)
  have hσc j : ∀ᵐ ω ∂P, Continuous (fun t => σ j t ω) :=
    hKc.mono fun _ hc => (continuous_adjointInverseDiffusion j).comp hc.matrix_conjTranspose
  have ht := tagged_matrix_sde B hB ℱ hBa hind true σ hσa hσc
    (fun t ω => (K t ω)ᴴ) (fun t ω => (-ν) • (K t ω)ᴴ) (by
      intro r i k S
      have hr := hKres r i k S
      unfold matrixIntegralValue at hr
      exact hr)
  have he : taggedMatrixCoeff true σ =
      (fun q t ω => inverseAdjointCoefficient (K t ω) q) := by
    funext q t ω
    rcases q with ⟨b,j⟩
    cases b <;> rfl
  have hc := coordinateItoSum_congr hB ℱ hBa hind (taggedMatrixCoeff true σ)
    (fun q t ω => inverseAdjointCoefficient (K t ω) q)
    (taggedMatrixCoeff_adapted ℱ true σ hσa)
    (fun q t => (continuous_inverseAdjointCoefficient q).comp_stronglyMeasurable (hKa t))
    (taggedMatrixCoeff_continuous true σ hσc)
    (fun q => hKc.mono fun _ hk => (continuous_inverseAdjointCoefficient q).comp hk)
    (Eventually.of_forall fun ω t q => congrFun (congrFun (congrFun he q) t) ω)
  intro r i k S
  exact (ht r i k S).trans (hc.mono fun _ h => h S r i k)

/-- The actual constructed interior process has the canonical common-driver
forcing equation. Its restricted residual is proved by the integral
construction, and is not a premise of this theorem. -/
theorem interior_common_residual (M : ℝ≥0 → Ω → Matrix n n ℂ) (μ : ℝ)
    (hMa : StronglyAdapted ℱ M) (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (X₀ : Matrix n n ℂ) :
    ∀ r i k S, (fun ω => matrixEntryCoordinate
      (interiorProcess (fun j => hB (false,j)) ℱ (fun j => hBa (false,j))
        (fun j => hind (false,j)) M μ hMa hMc X₀) r i k S ω -
      matrixEntryCoordinate
      (interiorProcess (fun j => hB (false,j)) ℱ (fun j => hBa (false,j))
        (fun j => hind (false,j)) M μ hMa hMc X₀) r i k 0 ω -
      ∫ u in Ioc (0 : ℝ) (S : ℝ),
        matrixEntryCoordinate (fun t ω => forcingDrift μ (M t ω)) r i k u.toNNReal ω) =ᵐ[P]
      coordinateItoSum hB ℱ hBa hind (fun q t ω => forcingCoefficient (M t ω) q)
        (fun q t => (continuous_forcingCoefficient q).comp_stronglyMeasurable (hMa t))
        (fun q => hMc.mono fun _ hc => (continuous_forcingCoefficient q).comp hc) r i k S := by
  have ht := tagged_matrix_sde B hB ℱ hBa hind false (interiorDiffusion M)
    (interiorDiffusion_adapted ℱ M hMa) (interiorDiffusion_continuous M hMc)
    (interiorProcess (fun j => hB (false,j)) ℱ (fun j => hBa (false,j))
      (fun j => hind (false,j)) M μ hMa hMc X₀) (interiorDrift M μ)
    (fun r i k S => interiorProcess_coordinate_residual_ae (fun j => hB (false,j)) ℱ
      (fun j => hBa (false,j)) (fun j => hind (false,j)) M μ hMa hMc X₀ r i k S)
  have he : taggedMatrixCoeff false (interiorDiffusion M) =
      (fun q t ω => forcingCoefficient (M t ω) q) := by
    funext q t ω
    rcases q with ⟨b,j⟩
    cases b <;> rfl
  have hc := coordinateItoSum_congr hB ℱ hBa hind
    (taggedMatrixCoeff false (interiorDiffusion M))
    (fun q t ω => forcingCoefficient (M t ω) q)
    (taggedMatrixCoeff_adapted ℱ false (interiorDiffusion M) (interiorDiffusion_adapted ℱ M hMa))
    (fun q t => (continuous_forcingCoefficient q).comp_stronglyMeasurable (hMa t))
    (taggedMatrixCoeff_continuous false (interiorDiffusion M) (interiorDiffusion_continuous M hMc))
    (fun q => hMc.mono fun _ hm => (continuous_forcingCoefficient q).comp hm)
    (Eventually.of_forall fun ω t q => congrFun (congrFun (congrFun he q) t) ω)
  intro r i k S
  have hr := ht r i k S
  unfold interiorDrift at hr
  exact hr.trans (hc.mono fun _ h => h S r i k)

end MatrixBougerol.VariationInputEquations
