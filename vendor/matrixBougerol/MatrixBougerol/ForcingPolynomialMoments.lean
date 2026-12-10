module

public import MatrixBougerol.ForcingPolynomialMomentsNative
public import MatrixBougerol.MultiplicativePolynomialMoments

/-! All polynomial moments of the actual source forcing on finite time
prefixes. The tensor square of the multiplicative solution and the literal
forcing form an actual homogeneous linear SDE. No forcing or multiplicative
moment, inverse, or bounded coefficient hypothesis is supplied. -/

@[expose] public section

open Matrix Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology Matrix.Norms.L2Operator
open LaguerreGeneral.Internal MatrixBougerol.LinearQuadraticLift
open MatrixBougerol.MultiplicativeCoordinates MatrixBougerol.HermitianForcingIntegral
open MatrixBougerol.MatrixMultiplicativeUniqueness MatrixBougerol.MatrixItoProduct
open MatrixBougerol.JointSourceMatrices

namespace MatrixBougerol.ForcingPolynomialMoments

variable {n Ω : Type*} [Fintype n] [DecidableEq n] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- The actual forcing driven by the false block has every dyadic finite-
prefix moment whenever M satisfies its genuine native true-block source
SDE from I. All needed moments are produced by the linear tensor extension. -/
theorem source_forcing_uniform_dyadic_moments
    (k : ℕ) (B : (Bool × (n × n × Bool)) → ℝ≥0 → Ω → ℝ)
    (hB : ∀ a, IsBrownianReal (B a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω-B a s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ a b, a ≠ b → ∀ s t, s ≤ t →
      IndepFun (fun ω => B a t ω-B a s ω) (fun ω => B b t ω-B b s ω) P)
    (hjoint : ∀ a b, a ≠ b → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => (B a t ω-B a s ω,B b t ω-B b s ω)) inferInstance) (ℱ s) P)
    (ν μ : ℝ) (M : ℝ≥0 → Ω → Matrix n n ℂ) (hMa : StronglyAdapted ℱ M)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (hM0 : M 0 =ᵐ[P] fun _ => 1)
    (hMI : ∀ r i j T, (fun ω => matrixEntryCoordinate M r i j T ω-
      matrixEntryCoordinate M r i j 0 ω-∫ u in Ioc (0 : ℝ) (T : ℝ),
      matrixEntryCoordinate (fun t ω => ν • M t ω) r i j u.toNNReal ω) =ᵐ[P]
      matrixIntegralValue (fun a => B (true,a)) (fun a => hB (true,a)) ℱ
        (fun a => hBa (true,a)) (fun a => hind (true,a))
        forwardDiffusion continuous_forwardDiffusion M hMa hMc r i j T) :
    let F := sourceForcingIntegral (fun a => hB (false,a)) ℱ (fun a => hBa (false,a))
      (fun a => hind (false,a)) M μ hMa hMc
    ∀ T, ∃ C : ℝ≥0, ∀ t, t ≤ T →
      Integrable (fun ω => ‖F t ω‖^(2^(k+1))) P ∧
        (∫ ω, ‖F t ω‖^(2^(k+1)) ∂P) ≤ (C:ℝ) := by
  dsimp only
  let X := fun t ω => coordinatesOfMatrix (M t ω)
  have hXa : StronglyAdapted ℱ X := fun t => continuous_coordinatesOfMatrix.comp_stronglyMeasurable (hMa t)
  have hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) :=
    hMc.mono fun _ hc => continuous_coordinatesOfMatrix.comp hc
  let A := MultiplicativePolynomialMoments.driftLinear (n := n) ν
  let S := taggedLinear true (MultiplicativePolynomialMoments.forwardLinear (n := n))
  have hXI := MultiplicativePolynomialMoments.native_residual_to_linear_coordinates
    (fun a => B (true,a)) (fun a => hB (true,a)) ℱ (fun a => hBa (true,a))
    (fun a => hind (true,a)) MultiplicativePolynomialMoments.forwardLinear
    forwardDiffusion continuous_forwardDiffusion MultiplicativePolynomialMoments.forwardLinear_matrix_representation
    ν M hMa hMc hMI
  have hXC := tagged_linear_sde B hB ℱ hBa hind true MultiplicativePolynomialMoments.forwardLinear
    X X (fun t ω => A (X t ω)) hXa hXc hXI
  let Q := tensorProcess M
  have hQa : StronglyAdapted ℱ Q := tensorProcess_adapted ℱ M hMa
  have hQc : ∀ᵐ ω ∂P, Continuous (fun t => Q t ω) := tensorProcess_continuous M hMc
  have hQI := quadratic_lift_sde B hB ℱ hBa hind hcross hjoint A S X hXa hXc hXC
  let F := sourceForcingIntegral (fun a => hB (false,a)) ℱ (fun a => hBa (false,a))
    (fun a => hind (false,a)) M μ hMa hMc
  have hF := sourceForcingIntegral_spec (fun a => hB (false,a)) ℱ (fun a => hBa (false,a))
    (fun a => hind (false,a)) M μ hMa hMc
  let G := fun t ω => coordinatesOfMatrix (F t ω)
  have hGa : StronglyAdapted ℱ G := fun t => continuous_coordinatesOfMatrix.comp_stronglyMeasurable (hF.1 t)
  have hGc : ∀ᵐ ω ∂P, Continuous (fun t => G t ω) :=
    hF.2.mono fun _ hc => continuous_coordinatesOfMatrix.comp hc.1
  have hGI := forcing_residual_to_tensor (fun a => B (false,a)) (fun a => hB (false,a)) ℱ
    (fun a => hBa (false,a)) (fun a => hind (false,a)) M μ hMa hMc
  have hGC := tagged_linear_sde B hB ℱ hBa hind false diffusionLinear Q G
    (fun t ω => driftLinear μ (Q t ω)) hQa hQc hGI
  let Y := extensionProcess Q G
  have hYa : StronglyAdapted ℱ Y := extensionProcess_adapted ℱ Q G hQa hGa
  have hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) := extensionProcess_continuous Q G hQc hGc
  let y₀ := Sum.elim (quadraticLift (coordinatesOfMatrix (1 : Matrix n n ℂ))) (0 : n × n × Bool → ℝ)
  have hY0 : Y 0 =ᵐ[P] fun _ => y₀ := by
    filter_upwards [hM0,hF.2] with ω hm hf
    funext p
    cases p with
    | inl c => change quadraticLift (coordinatesOfMatrix (M 0 ω)) c = _; rw [hm]; rfl
    | inr c =>
      change coordinatesOfMatrix (F 0 ω) c = 0
      have hf0 : F 0 ω = 0 := hf.2.1
      rw [hf0]
      exact congrFun (Equation6CoordinateLipschitz.coordinatesLinear (n := n)).map_zero c
  have hYI := extension_sde B hB ℱ hBa hind (liftDrift A S) (liftDiffusion S)
    (driftLinear μ) (taggedLinear false diffusionLinear) Q G hQa hGa hQc hGc hQI hGC
  have hAll := LinearSDEFourthMoment.homogeneous_linear_uniform_dyadic_moments k B hB ℱ hBa hind
    hcross hjoint (extensionLinear (liftDrift A S) (driftLinear μ))
    (fun a => extensionLinear (liftDiffusion S a) (taggedLinear false diffusionLinear a))
    y₀ Y hYa hYc hY0 hYI
  intro T
  obtain ⟨C,hC⟩ := hAll T
  let L := (Equation6CoordinateLipschitz.matrixLinear (n := n)).comp
    (lowerProjection (η := (n × n × Bool) × (n × n × Bool)) (ι := n × n × Bool))
  refine ⟨‖L‖₊^(2^(k+1))*C,fun t ht => ?_⟩
  have h := MultiplicativePolynomialMoments.integrable_norm_pow_linear_image L (Y t)
    ((hYa t).mono (ℱ.le t)).aestronglyMeasurable (2^(k+1)) (hC t ht).1
  have he ω : L (Y t ω) = F t ω := matrixOfCoordinates_coordinatesOfMatrix _
  refine ⟨by simpa only [he] using h.1,?_⟩
  calc
    _ = ∫ ω, ‖L (Y t ω)‖^(2^(k+1)) ∂P :=
      integral_congr_ae (Eventually.of_forall fun ω => congrArg (fun A : Matrix n n ℂ => ‖A‖^(2^(k+1))) (he ω).symm)
    _ ≤ ‖L‖^(2^(k+1))*(∫ ω, ‖Y t ω‖^(2^(k+1)) ∂P) := h.2
    _ ≤ ‖L‖^(2^(k+1))*(C:ℝ) :=
      mul_le_mul_of_nonneg_left (hC t ht).2 (pow_nonneg (norm_nonneg _) _)
    _ = _ := by simp only [NNReal.coe_mul,NNReal.coe_pow,coe_nnnorm]

end MatrixBougerol.ForcingPolynomialMoments
