module

public import MatrixBougerol.ForcingPolynomialMomentsNatural
public import MatrixBougerol.MultiplicativePolynomialMomentsNatural

/-! Closed source-only construction of native multiplicative matrices, their
true inverse, their actual forcing integral, and all finite-prefix dyadic
moments of all three. No moment or decay assumption is supplied. -/

@[expose] public section

open Matrix Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology Matrix.Norms.L2Operator
open LaguerreGeneral.Internal
open MatrixBougerol.FiniteBrownianFiltration MatrixBougerol.JointSourceMatrices
open MatrixBougerol.MatrixItoProduct MatrixBougerol.HermitianForcingIntegral
open MatrixBougerol.WNaturalVariationConstructionMatrices MatrixBougerol.NaturalFiltrationItoTransfer

namespace MatrixBougerol.ForcingPolynomialMoments

variable {n Ω : Type*} [Fintype n] [DecidableEq n] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- Original Brownian-model inputs alone construct the actual source M/K/F
and every dyadic polynomial moment, retaining the native canonical equations
and exact inverse identities. The parameter ν is any real drift. -/
theorem exists_source_matrices_forcing_all_polynomial_moments
    (B : (Bool × (n × n × Bool)) → ℝ≥0 → Ω → ℝ)
    (hB : ∀ a, IsBrownianReal (B a) P) (mB : ∀ a t, Measurable (B a t))
    (hpath : iIndepFun (fun a ω t => B a t ω) P) (ν μ : ℝ) :
    let W := fun a => B (true,a)
    let hW := fun a => hB (true,a)
    let mW := fun a t => mB (true,a) t
    let hWi := hpath.precomp (show Function.Injective (fun a : n × n × Bool => (true,a)) from
      fun _ _ h => congrArg Prod.snd h)
    ∃ M K : ℝ≥0 → Ω → Matrix n n ℂ,
    ∃ hMa : StronglyAdapted (naturalFiltration mW) M,
    ∃ hKa : StronglyAdapted (naturalFiltration mW) K,
    ∃ hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω),
    ∃ hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω),
      (∀ᵐ ω ∂P, M 0 ω = 1 ∧ K 0 ω = 1) ∧
      (∀ᵐ ω ∂P, ∀ t, IsUnit (M t ω) ∧ M t ω * K t ω = 1 ∧ K t ω * M t ω = 1 ∧
        K t ω = (M t ω)⁻¹ ∧ (K t ω)ᴴ = ((M t ω)ᴴ)⁻¹) ∧
      (∀ r i j T, (fun ω => matrixEntryCoordinate M r i j T ω - matrixEntryCoordinate M r i j 0 ω -
        ∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate (fun t ω => ν • M t ω) r i j u.toNNReal ω) =ᵐ[P]
        matrixIntegralValue W hW (naturalFiltration mW)
          (stronglyAdapted_coordinate mW) (native_increment_indep W hW mW hWi)
          forwardDiffusion continuous_forwardDiffusion M hMa hMc r i j T) ∧
      (∀ r i j T, (fun ω => matrixEntryCoordinate K r i j T ω - matrixEntryCoordinate K r i j 0 ω -
        ∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate (fun t ω => (-ν) • K t ω) r i j u.toNNReal ω) =ᵐ[P]
        matrixIntegralValue W hW (naturalFiltration mW)
          (stronglyAdapted_coordinate mW) (native_increment_indep W hW mW hWi)
          inverseDiffusion continuous_inverseDiffusion K hKa hKc r i j T) ∧
      (∀ r i j T, (fun ω => matrixEntryCoordinate (fun t ω => (K t ω)ᴴ) r i j T ω -
        matrixEntryCoordinate (fun t ω => (K t ω)ᴴ) r i j 0 ω -
        ∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate (fun t ω => (-ν) • (K t ω)ᴴ) r i j u.toNNReal ω) =ᵐ[P]
        matrixIntegralValue W hW (naturalFiltration mW)
          (stronglyAdapted_coordinate mW) (native_increment_indep W hW mW hWi)
          adjointInverseDiffusion continuous_adjointInverseDiffusion (fun t ω => (K t ω)ᴴ)
          (fun t => continuous_adjoint.comp_stronglyMeasurable (hKa t))
          (hKc.mono fun _ hc => continuous_adjoint.comp hc) r i j T) ∧
      (∀ k T, ∃ C : ℝ≥0, ∀ t, t ≤ T →
        Integrable (fun ω => ‖M t ω‖^(2^(k+1))) P ∧
          (∫ ω, ‖M t ω‖^(2^(k+1)) ∂P) ≤ (C:ℝ)) ∧
      (∀ k T, ∃ C : ℝ≥0, ∀ t, t ≤ T →
        Integrable (fun ω => ‖K t ω‖^(2^(k+1))) P ∧
          (∫ ω, ‖K t ω‖^(2^(k+1)) ∂P) ≤ (C:ℝ)) ∧
      let ℱ := naturalFiltration mB
      let hBa := stronglyAdapted_coordinate mB
      let hind := VariationSDEConstruction.driver_increment_indep_past B hB mB hpath
      let hMjoint := stronglyAdapted_transfer mW ℱ (W_adapted mB) M hMa
      let F := sourceForcingIntegral (fun a => hB (false,a)) ℱ (fun a => hBa (false,a))
        (fun a => hind (false,a)) M μ hMjoint hMc
      ∀ k T, ∃ C : ℝ≥0, ∀ t, t ≤ T →
        Integrable (fun ω => ‖F t ω‖^(2^(k+1))) P ∧
          (∫ ω, ‖F t ω‖^(2^(k+1)) ∂P) ≤ (C:ℝ) := by
  dsimp only
  let W := fun a => B (true,a)
  let hW := fun a => hB (true,a)
  let mW := fun a t => mB (true,a) t
  have hWi : iIndepFun (fun a ω t => W a t ω) P :=
    hpath.precomp (g := fun a : n × n × Bool => (true,a)) (fun _ _ h => congrArg Prod.snd h)
  obtain ⟨M,K,hMa,hKa,hMc,hKc,hinit,hinv,hMI,hKI,hAI,hMom,hKom⟩ :=
    MultiplicativePolynomialMoments.exists_natural_matrices_with_all_polynomial_moments W hW mW hWi ν
  refine ⟨M,K,hMa,hKa,hMc,hKc,hinit,hinv,hMI,hKI,hAI,hMom,hKom,?_⟩
  intro k
  exact natural_source_forcing_uniform_dyadic_moments k B hB mB hpath ν μ M hMa hMc
    (hinit.mono fun _ h => h.1) hMI

end MatrixBougerol.ForcingPolynomialMoments
