module

public import MatrixBougerol.MultiplicativePolynomialMomentsCoordinates

/-! Conversion of an actual native matrix equation into its genuine finite
homogeneous linear coordinate SDE. The coefficient representation is proved
for the forward and inverse paper coefficients below; no moment class is
assumed. -/

@[expose] public section

open Matrix Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology Matrix.Norms.L2Operator
open LaguerreGeneral.Internal
open MatrixBougerol.MultiplicativeCoordinates MatrixBougerol.MultiplicativeInverseCoordinates
open MatrixBougerol.JointSourceMatrices MatrixBougerol.MatrixItoProduct
open MatrixBougerol.MatrixMultiplicativeUniqueness

namespace MatrixBougerol.MultiplicativePolynomialMoments

variable {n Ω : Type*} [Fintype n] [DecidableEq n] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]

omit [DecidableEq n] in
/-- The native matrix canonical integrals equal their literal linear-coordinate
integrals whenever the actual coefficient maps have this real-linear
representation. This is an exact deterministic representation, not a
stochastic-integrability or covariance premise. -/
theorem native_linear_integral_coordinates
    (W : (n × n × Bool) → ℝ≥0 → Ω → ℝ) (hW : ∀ a, IsBrownianReal (W a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hWa : ∀ a, StronglyAdapted ℱ (W a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => W a t ω-W a s ω) inferInstance) (ℱ s) P)
    (S : (n × n × Bool) → (n × n × Bool → ℝ) →L[ℝ] (n × n × Bool → ℝ))
    (σ : (n × n × Bool) → Matrix n n ℂ → Matrix n n ℂ) (hσ : ∀ a, Continuous (σ a))
    (hσeq : ∀ a z, matrixOfCoordinates (S a z) = σ a (matrixOfCoordinates z))
    (M : ℝ≥0 → Ω → Matrix n n ℂ) (hMa : StronglyAdapted ℱ M)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (r : Bool) (i j : n) :
    matrixIntegralValue W hW ℱ hWa hind σ hσ M hMa hMc r i j =
      fun T ω => ∑ a, continuousLocalIto (hW a) ℱ (hWa a) (hind a)
        (fun t ω => S a (coordinatesOfMatrix (M t ω)) (i,j,r))
        (fun t => ((continuous_apply (i,j,r)).comp (S a).continuous).comp_stronglyMeasurable
          (continuous_coordinatesOfMatrix.comp_stronglyMeasurable (hMa t)))
        (hMc.mono fun _ hc => ((continuous_apply (i,j,r)).comp (S a).continuous).comp
          (continuous_coordinatesOfMatrix.comp hc)) T ω := by
  have h := matrixIntegralValue_coordinates W hW ℱ hWa hind σ hσ
    (fun a z => S a z) (fun a c => (continuous_apply c).comp (S a).continuous) hσeq
    (fun t ω => coordinatesOfMatrix (M t ω))
    (fun t => continuous_coordinatesOfMatrix.comp_stronglyMeasurable (hMa t))
    (hMc.mono fun _ hc => continuous_coordinatesOfMatrix.comp hc) r i j
  have hp : (fun t ω => matrixOfCoordinates (coordinatesOfMatrix (M t ω))) = M := by
    funext t ω
    exact matrixOfCoordinates_coordinatesOfMatrix (M t ω)
  have he := matrixIntegralValue_congr_process W hW ℱ hWa hind σ hσ
    (fun t ω => matrixOfCoordinates (coordinatesOfMatrix (M t ω))) M
    (fun t => continuous_matrixOfCoordinates.comp_stronglyMeasurable
      (continuous_coordinatesOfMatrix.comp_stronglyMeasurable (hMa t))) hMa
    (hMc.mono fun _ hc => continuous_matrixOfCoordinates.comp (continuous_coordinatesOfMatrix.comp hc))
    hMc hp r i j
  exact he.symm.trans h

omit [DecidableEq n] in
/-- Actual native linear matrix SDE residuals give actual scalar canonical
linear residuals, without a solution moment premise. -/
theorem native_residual_to_linear_coordinates
    (W : (n × n × Bool) → ℝ≥0 → Ω → ℝ) (hW : ∀ a, IsBrownianReal (W a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hWa : ∀ a, StronglyAdapted ℱ (W a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => W a t ω-W a s ω) inferInstance) (ℱ s) P)
    (S : (n × n × Bool) → (n × n × Bool → ℝ) →L[ℝ] (n × n × Bool → ℝ))
    (σ : (n × n × Bool) → Matrix n n ℂ → Matrix n n ℂ) (hσ : ∀ a, Continuous (σ a))
    (hσeq : ∀ a z, matrixOfCoordinates (S a z) = σ a (matrixOfCoordinates z))
    (ν : ℝ) (M : ℝ≥0 → Ω → Matrix n n ℂ) (hMa : StronglyAdapted ℱ M)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hMI : ∀ r i j T, (fun ω => matrixEntryCoordinate M r i j T ω-
      matrixEntryCoordinate M r i j 0 ω-∫ u in Ioc (0 : ℝ) (T : ℝ),
      matrixEntryCoordinate (fun t ω => ν • M t ω) r i j u.toNNReal ω) =ᵐ[P]
      matrixIntegralValue W hW ℱ hWa hind σ hσ M hMa hMc r i j T) :
    ∀ c T, (fun ω => coordinatesOfMatrix (M T ω) c-coordinatesOfMatrix (M 0 ω) c-
      ∫ u in Ioc (0 : ℝ) (T : ℝ), driftLinear ν (coordinatesOfMatrix (M u.toNNReal ω)) c) =ᵐ[P]
      fun ω => ∑ a, continuousLocalIto (hW a) ℱ (hWa a) (hind a)
        (fun t ω => S a (coordinatesOfMatrix (M t ω)) c)
        (fun t => ((continuous_apply c).comp (S a).continuous).comp_stronglyMeasurable
          (continuous_coordinatesOfMatrix.comp_stronglyMeasurable (hMa t)))
        (hMc.mono fun _ hc => ((continuous_apply c).comp (S a).continuous).comp
          (continuous_coordinatesOfMatrix.comp hc)) T ω := by
  rintro ⟨i,j,r⟩ T
  have h := hMI r i j T
  rw [native_linear_integral_coordinates W hW ℱ hWa hind S σ hσ hσeq M hMa hMc r i j] at h
  convert h using 1
  funext ω
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun u => by
    cases r <;> simp [driftLinear_apply,driftCoordinates,coordinatesOfMatrix,
      matrixEntryCoordinate,ComplexItoProduct.complexCoordinate,Complex.real_smul]

lemma forwardLinear_matrix_representation (a : n × n × Bool) (z : n × n × Bool → ℝ) :
    matrixOfCoordinates (forwardLinear a z) = forwardDiffusion a (matrixOfCoordinates z) :=
  matrixOfCoordinates_diffusion a z

lemma inverseLinear_matrix_representation (a : n × n × Bool) (z : n × n × Bool → ℝ) :
    matrixOfCoordinates (inverseLinear a z) = inverseDiffusion a (matrixOfCoordinates z) :=
  matrixOfCoordinates_inverseDiffusion a z

end MatrixBougerol.MultiplicativePolynomialMoments
