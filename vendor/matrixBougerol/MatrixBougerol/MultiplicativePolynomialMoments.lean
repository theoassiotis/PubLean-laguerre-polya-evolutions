module

public import MatrixBougerol.MultiplicativePolynomialMomentsNative
public import MatrixBougerol.LinearSDEFourthMoment

/-! Produced polynomial moments for actual source-native multiplicative
matrices. Real homogeneous-linear coefficients and their tensor lifts supply
all moments internally. No solution moment or invertibility premise occurs. -/

@[expose] public section

open Matrix Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology Matrix.Norms.L2Operator
open LaguerreGeneral.Internal MatrixBougerol.LinearQuadraticLift
open MatrixBougerol.MultiplicativeCoordinates MatrixBougerol.JointSourceMatrices
open MatrixBougerol.MatrixItoProduct MatrixBougerol.MatrixMultiplicativeUniqueness

namespace MatrixBougerol.MultiplicativePolynomialMoments

variable {n Ω : Type*} [Fintype n] [DecidableEq n] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- Ordinary bounded-linear-image transfer of an actual integrable norm
power. This analytic lemma makes no stochastic moment assertion. -/
theorem integrable_norm_pow_linear_image
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (f : Ω → E) (hf : AEStronglyMeasurable f P)
    (p : ℕ) (hp : Integrable (fun ω => ‖f ω‖^p) P) :
    Integrable (fun ω => ‖L (f ω)‖^p) P ∧
      (∫ ω, ‖L (f ω)‖^p ∂P) ≤ ‖L‖^p*(∫ ω, ‖f ω‖^p ∂P) := by
  have hb ω : ‖L (f ω)‖^p ≤ ‖L‖^p*‖f ω‖^p := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm (f ω)) p
  have hi : Integrable (fun ω => ‖L (f ω)‖^p) P :=
    (hp.const_mul (‖L‖^p)).mono' ((L.continuous.comp_aestronglyMeasurable hf).norm.pow p)
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
        exact hb ω)
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫ ω, ‖L‖^p*‖f ω‖^p ∂P := integral_mono_ae hi (hp.const_mul _) (Eventually.of_forall hb)
    _ = _ := integral_const_mul _ _

/-- Every actual native matrix SDE with these literal homogeneous linear
coordinate coefficients has every dyadic moment on finite time prefixes.
The coefficient representation is algebraic, not a moment hypothesis. -/
theorem native_linear_uniform_dyadic_moments
    (k : ℕ) (W : (n × n × Bool) → ℝ≥0 → Ω → ℝ) (hW : ∀ a, IsBrownianReal (W a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hWa : ∀ a, StronglyAdapted ℱ (W a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => W a t ω-W a s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ a b, a ≠ b → ∀ s t, s ≤ t →
      IndepFun (fun ω => W a t ω-W a s ω) (fun ω => W b t ω-W b s ω) P)
    (hjoint : ∀ a b, a ≠ b → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => (W a t ω-W a s ω,W b t ω-W b s ω)) inferInstance) (ℱ s) P)
    (S : (n × n × Bool) → (n × n × Bool → ℝ) →L[ℝ] (n × n × Bool → ℝ))
    (σ : (n × n × Bool) → Matrix n n ℂ → Matrix n n ℂ) (hσ : ∀ a, Continuous (σ a))
    (hσeq : ∀ a z, matrixOfCoordinates (S a z) = σ a (matrixOfCoordinates z))
    (ν : ℝ) (M : ℝ≥0 → Ω → Matrix n n ℂ) (hMa : StronglyAdapted ℱ M)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (hM0 : M 0 =ᵐ[P] fun _ => 1)
    (hMI : ∀ r i j T, (fun ω => matrixEntryCoordinate M r i j T ω-
      matrixEntryCoordinate M r i j 0 ω-∫ u in Ioc (0 : ℝ) (T : ℝ),
      matrixEntryCoordinate (fun t ω => ν • M t ω) r i j u.toNNReal ω) =ᵐ[P]
      matrixIntegralValue W hW ℱ hWa hind σ hσ M hMa hMc r i j T) :
    ∀ T, ∃ C : ℝ≥0, ∀ t, t ≤ T →
      Integrable (fun ω => ‖M t ω‖^(2^(k+1))) P ∧
        (∫ ω, ‖M t ω‖^(2^(k+1)) ∂P) ≤ (C:ℝ) := by
  let X := fun t ω => coordinatesOfMatrix (M t ω)
  have hXa : StronglyAdapted ℱ X := fun t => continuous_coordinatesOfMatrix.comp_stronglyMeasurable (hMa t)
  have hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) :=
    hMc.mono fun _ hc => continuous_coordinatesOfMatrix.comp hc
  have hX0 : X 0 =ᵐ[P] fun _ => coordinatesOfMatrix (1 : Matrix n n ℂ) :=
    hM0.mono fun _ h => congrArg coordinatesOfMatrix h
  have hXI := native_residual_to_linear_coordinates W hW ℱ hWa hind S σ hσ hσeq ν M hMa hMc hMI
  have hAll := LinearSDEFourthMoment.homogeneous_linear_uniform_dyadic_moments k W hW ℱ hWa hind
    hcross hjoint (driftLinear ν) S (coordinatesOfMatrix (1 : Matrix n n ℂ)) X hXa hXc hX0 hXI
  intro T
  obtain ⟨C,hC⟩ := hAll T
  let L := Equation6CoordinateLipschitz.matrixLinear (n := n)
  refine ⟨‖L‖₊^(2^(k+1))*C,fun t ht => ?_⟩
  have h := integrable_norm_pow_linear_image L (X t) ((hXa t).mono (ℱ.le t)).aestronglyMeasurable
    (2^(k+1)) (hC t ht).1
  have he ω : L (X t ω) = M t ω := matrixOfCoordinates_coordinatesOfMatrix _
  refine ⟨by simpa only [he] using h.1,?_⟩
  calc
    _ = ∫ ω, ‖L (X t ω)‖^(2^(k+1)) ∂P := integral_congr_ae (Eventually.of_forall fun ω => congrArg (fun A : Matrix n n ℂ => ‖A‖^(2^(k+1))) (he ω).symm)
    _ ≤ ‖L‖^(2^(k+1))*(∫ ω, ‖X t ω‖^(2^(k+1)) ∂P) := h.2
    _ ≤ ‖L‖^(2^(k+1))*(C:ℝ) :=
      mul_le_mul_of_nonneg_left (hC t ht).2 (pow_nonneg (norm_nonneg _) _)
    _ = _ := by simp only [NNReal.coe_mul,NNReal.coe_pow,coe_nnnorm]

/-- Actual source forward matrices have all dyadic finite-prefix moments;
no moment, inverse, or extra coefficient hypothesis is supplied. -/
theorem native_forward_uniform_dyadic_moments
    (k : ℕ) (W : (n × n × Bool) → ℝ≥0 → Ω → ℝ) (hW : ∀ a, IsBrownianReal (W a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hWa : ∀ a, StronglyAdapted ℱ (W a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => W a t ω-W a s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ a b, a ≠ b → ∀ s t, s ≤ t →
      IndepFun (fun ω => W a t ω-W a s ω) (fun ω => W b t ω-W b s ω) P)
    (hjoint : ∀ a b, a ≠ b → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => (W a t ω-W a s ω,W b t ω-W b s ω)) inferInstance) (ℱ s) P)
    (ν : ℝ) (M : ℝ≥0 → Ω → Matrix n n ℂ) (hMa : StronglyAdapted ℱ M)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (hM0 : M 0 =ᵐ[P] fun _ => 1)
    (hMI : ∀ r i j T, (fun ω => matrixEntryCoordinate M r i j T ω-
      matrixEntryCoordinate M r i j 0 ω-∫ u in Ioc (0 : ℝ) (T : ℝ),
      matrixEntryCoordinate (fun t ω => ν • M t ω) r i j u.toNNReal ω) =ᵐ[P]
      matrixIntegralValue W hW ℱ hWa hind forwardDiffusion continuous_forwardDiffusion M hMa hMc r i j T) :
    ∀ T, ∃ C : ℝ≥0, ∀ t, t ≤ T →
      Integrable (fun ω => ‖M t ω‖^(2^(k+1))) P ∧
        (∫ ω, ‖M t ω‖^(2^(k+1)) ∂P) ≤ (C:ℝ) := by
  exact native_linear_uniform_dyadic_moments k W hW ℱ hWa hind hcross hjoint
    forwardLinear forwardDiffusion continuous_forwardDiffusion forwardLinear_matrix_representation
    ν M hMa hMc hM0 hMI

/-- Actual source inverse matrices have all dyadic finite-prefix moments;
no moment, inverse, or extra coefficient hypothesis is supplied. -/
theorem native_inverse_uniform_dyadic_moments
    (k : ℕ) (W : (n × n × Bool) → ℝ≥0 → Ω → ℝ) (hW : ∀ a, IsBrownianReal (W a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hWa : ∀ a, StronglyAdapted ℱ (W a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => W a t ω-W a s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ a b, a ≠ b → ∀ s t, s ≤ t →
      IndepFun (fun ω => W a t ω-W a s ω) (fun ω => W b t ω-W b s ω) P)
    (hjoint : ∀ a b, a ≠ b → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => (W a t ω-W a s ω,W b t ω-W b s ω)) inferInstance) (ℱ s) P)
    (ν : ℝ) (M : ℝ≥0 → Ω → Matrix n n ℂ) (hMa : StronglyAdapted ℱ M)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (hM0 : M 0 =ᵐ[P] fun _ => 1)
    (hMI : ∀ r i j T, (fun ω => matrixEntryCoordinate M r i j T ω-
      matrixEntryCoordinate M r i j 0 ω-∫ u in Ioc (0 : ℝ) (T : ℝ),
      matrixEntryCoordinate (fun t ω => ν • M t ω) r i j u.toNNReal ω) =ᵐ[P]
      matrixIntegralValue W hW ℱ hWa hind inverseDiffusion continuous_inverseDiffusion M hMa hMc r i j T) :
    ∀ T, ∃ C : ℝ≥0, ∀ t, t ≤ T →
      Integrable (fun ω => ‖M t ω‖^(2^(k+1))) P ∧
        (∫ ω, ‖M t ω‖^(2^(k+1)) ∂P) ≤ (C:ℝ) := by
  exact native_linear_uniform_dyadic_moments k W hW ℱ hWa hind hcross hjoint
    inverseLinear inverseDiffusion continuous_inverseDiffusion inverseLinear_matrix_representation
    ν M hMa hMc hM0 hMI

end MatrixBougerol.MultiplicativePolynomialMoments
