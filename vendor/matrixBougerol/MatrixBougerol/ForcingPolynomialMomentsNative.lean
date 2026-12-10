module

public import MatrixBougerol.ForcingPolynomialMomentsCoefficients
public import MatrixBougerol.ForcingPolynomialMomentsTagged
public import MatrixBougerol.MultiplicativePolynomialMomentsNative

/-! The literal source forcing integral has the linear-input SDE induced by
the real tensor square of the multiplicative process. All integral equations
are proved from the canonical forcing construction, without moments. -/

@[expose] public section

open Matrix Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology Matrix.Norms.L2Operator
open LaguerreGeneral.Internal MatrixBougerol.LinearQuadraticLift
open MatrixBougerol.MultiplicativeCoordinates MatrixBougerol.HermitianForcingIntegral
open MatrixBougerol.MatrixMultiplicativeUniqueness MatrixBougerol.MatrixItoProduct
open MatrixBougerol.VariationProcess MatrixBougerol.ContinuousMatrixItoProduct

namespace MatrixBougerol.ForcingPolynomialMoments

variable {n Ω : Type*} [Fintype n] [DecidableEq n] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]

noncomputable def tensorProcess (M : ℝ≥0 → Ω → Matrix n n ℂ) :
    ℝ≥0 → Ω → ((n × n × Bool) × (n × n × Bool) → ℝ) :=
  fun t ω => quadraticLift (coordinatesOfMatrix (M t ω))

omit [Fintype n] [DecidableEq n] in
lemma tensorProcess_adapted (ℱ : Filtration ℝ≥0 mΩ)
    (M : ℝ≥0 → Ω → Matrix n n ℂ) (hMa : StronglyAdapted ℱ M) :
    StronglyAdapted ℱ (tensorProcess M) :=
  quadraticProcess_adapted ℱ _ (fun t => continuous_coordinatesOfMatrix.comp_stronglyMeasurable (hMa t))

omit [Fintype n] [DecidableEq n] [IsProbabilityMeasure P] in
lemma tensorProcess_continuous (M : ℝ≥0 → Ω → Matrix n n ℂ)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) :
    ∀ᵐ ω ∂P, Continuous (fun t => tensorProcess M t ω) :=
  quadraticProcess_continuous _ (hMc.mono fun _ hc => continuous_coordinatesOfMatrix.comp hc)

/-- The actual forcing coordinates solve the exact linear-input equation in
the tensor state. No SDE, L² class, or moment of the forcing is assumed. -/
theorem forcing_residual_to_tensor
    (B : (n × n × Bool) → ℝ≥0 → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω-B a s ω) inferInstance) (ℱ s) P)
    (M : ℝ≥0 → Ω → Matrix n n ℂ) (μ : ℝ) (hMa : StronglyAdapted ℱ M)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) :
    let F := sourceForcingIntegral hB ℱ hBa hind M μ hMa hMc
    ∀ c T, (fun ω => coordinatesOfMatrix (F T ω) c-coordinatesOfMatrix (F 0 ω) c-
      ∫ r in Ioc (0:ℝ) (T:ℝ), driftLinear μ (tensorProcess M r.toNNReal ω) c) =ᵐ[P]
      fun ω => ∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a)
        (fun t ω => diffusionLinear a (tensorProcess M t ω) c)
        (fun t => ((continuous_apply c).comp (diffusionLinear a).continuous).comp_stronglyMeasurable
          (tensorProcess_adapted ℱ M hMa t))
        ((tensorProcess_continuous M hMc).mono fun _ hc =>
          ((continuous_apply c).comp (diffusionLinear a).continuous).comp hc) T ω := by
  dsimp only
  rintro ⟨i,j,r⟩ T
  have h := interiorProcess_coordinate_residual_ae hB ℱ hBa hind M μ hMa hMc 0 r i j T
  have hp : interiorProcess hB ℱ hBa hind M μ hMa hMc 0 =
      sourceForcingIntegral hB ℱ hBa hind M μ hMa hMc := by
    funext t ω
    exact zero_add _
  have hd : (fun t ω => driftLinear μ (tensorProcess M t ω) (i,j,r)) =
      matrixEntryCoordinate (interiorDrift M μ) r i j := by
    funext t ω
    change driftLinear μ (fun p => coordinatesOfMatrix (M t ω) p.1*coordinatesOfMatrix (M t ω) p.2) (i,j,r) = _
    rw [driftLinear_rankOne]
    rw [matrixOfCoordinates_coordinatesOfMatrix]
    rfl
  have hi a : (fun t ω => diffusionLinear a (tensorProcess M t ω) (i,j,r)) =
      matrixEntryCoordinate (interiorDiffusion M a) r i j := by
    funext t ω
    change diffusionLinear a (fun p => coordinatesOfMatrix (M t ω) p.1*coordinatesOfMatrix (M t ω) p.2) (i,j,r) = _
    rw [diffusionLinear_rankOne]
    rw [matrixOfCoordinates_coordinatesOfMatrix]
    rfl
  have hs ω : (∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a)
      (fun t ω => diffusionLinear a (tensorProcess M t ω) (i,j,r))
      (fun t => ((continuous_apply (i,j,r)).comp (diffusionLinear a).continuous).comp_stronglyMeasurable
        (tensorProcess_adapted ℱ M hMa t))
      ((tensorProcess_continuous M hMc).mono fun _ hc =>
        ((continuous_apply (i,j,r)).comp (diffusionLinear a).continuous).comp hc) T ω) =
      ∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a)
        (matrixEntryCoordinate (interiorDiffusion M a) r i j)
        (interiorDiffusion_coordinate_adapted ℱ M hMa a r i j)
        (interiorDiffusion_coordinate_continuous M hMc a r i j) T ω := by
    apply Finset.sum_congr rfl
    intro a _
    exact congrFun (congrFun (continuousLocalIto_eq_of_integrand_eq (hB a) ℱ (hBa a) (hind a)
      _ _ _ _ _ _ (hi a)) T) ω
  filter_upwards [h] with ω hω
  have hdI : (∫ u in Ioc (0:ℝ) (T:ℝ), driftLinear μ (tensorProcess M u.toNNReal ω) (i,j,r)) =
      ∫ u in Ioc (0:ℝ) (T:ℝ), matrixEntryCoordinate (interiorDrift M μ) r i j u.toNNReal ω :=
    integral_congr_ae (Eventually.of_forall fun u => congrFun (congrFun hd u.toNNReal) ω)
  rw [hs,hdI]
  rw [hp] at hω
  convert hω using 1
  cases r <;> rfl

end MatrixBougerol.ForcingPolynomialMoments
