module

public import MatrixBougerol.ForcingPolynomialMoments
public import MatrixBougerol.WNaturalVariationConstruction

/-! Polynomial moments for the literal forcing constructed from a native
multiplicative matrix in W's own natural filtration. All common-filtration
Brownian and canonical transfer facts are proved internally. -/

@[expose] public section

open Matrix Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology Matrix.Norms.L2Operator
open LaguerreGeneral.Internal
open MatrixBougerol.FiniteBrownianFiltration MatrixBougerol.JointSourceMatrices
open MatrixBougerol.MatrixItoProduct MatrixBougerol.HermitianForcingIntegral
open MatrixBougerol.WNaturalVariationConstructionMatrices MatrixBougerol.WNaturalVariationConstruction
open MatrixBougerol.NaturalFiltrationItoTransfer

namespace MatrixBougerol.ForcingPolynomialMoments

variable {n Ω : Type*} [Fintype n] [DecidableEq n] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- An actual native W solution produces every finite-prefix forcing moment
in the original joint W/B model. No moment or decay parameter is assumed. -/
theorem natural_source_forcing_uniform_dyadic_moments
    (k : ℕ)
    (B : (Bool × (n × n × Bool)) → ℝ≥0 → Ω → ℝ)
    (hB : ∀ a, IsBrownianReal (B a) P) (mB : ∀ a t, Measurable (B a t))
    (hpath : iIndepFun (fun a ω t => B a t ω) P)
    (ν μ : ℝ) (M : ℝ≥0 → Ω → Matrix n n ℂ)
    (hMW : StronglyAdapted (naturalFiltration (fun a t => mB (true,a) t)) M)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (hM0 : M 0 =ᵐ[P] fun _ => 1)
    (hMI : ∀ r i j T, (fun ω => matrixEntryCoordinate M r i j T ω -
      matrixEntryCoordinate M r i j 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate (fun t ω => ν • M t ω) r i j u.toNNReal ω) =ᵐ[P]
      matrixIntegralValue (fun a => B (true,a)) (fun a => hB (true,a))
        (naturalFiltration (fun a t => mB (true,a) t))
        (stronglyAdapted_coordinate (fun a t => mB (true,a) t))
        (native_increment_indep (fun a => B (true,a)) (fun a => hB (true,a))
          (fun a t => mB (true,a) t) (hpath.precomp
            (show Function.Injective (fun a : n × n × Bool => (true,a)) from
              fun _ _ h => congrArg Prod.snd h)))
        forwardDiffusion continuous_forwardDiffusion M hMW hMc r i j T) :
    let ℱ := naturalFiltration mB
    let hBa := stronglyAdapted_coordinate mB
    let hind := VariationSDEConstruction.driver_increment_indep_past B hB mB hpath
    let hMa := stronglyAdapted_transfer (fun a t => mB (true,a) t) ℱ (W_adapted mB) M hMW
    let F := sourceForcingIntegral (fun a => hB (false,a)) ℱ (fun a => hBa (false,a))
      (fun a => hind (false,a)) M μ hMa hMc
    ∀ T, ∃ C : ℝ≥0, ∀ t, t ≤ T →
      Integrable (fun ω => ‖F t ω‖^(2^(k+1))) P ∧
        (∫ ω, ‖F t ω‖^(2^(k+1)) ∂P) ≤ (C:ℝ) := by
  dsimp only
  let ℱ := naturalFiltration mB
  let hBa := stronglyAdapted_coordinate mB
  let hind := VariationSDEConstruction.driver_increment_indep_past B hB mB hpath
  let hMa := stronglyAdapted_transfer (fun a t => mB (true,a) t) ℱ (W_adapted mB) M hMW
  have he := matrixIntegralValue_natural_transfer (fun a => B (true,a)) (fun a => hB (true,a))
    (fun a t => mB (true,a) t) ℱ (fun a => hBa (true,a)) (fun a => hind (true,a))
    forwardDiffusion continuous_forwardDiffusion M hMW hMc
  have hMIjoint r i j T : (fun ω => matrixEntryCoordinate M r i j T ω-
      matrixEntryCoordinate M r i j 0 ω-∫ u in Ioc (0:ℝ) (T:ℝ),
      matrixEntryCoordinate (fun t ω => ν • M t ω) r i j u.toNNReal ω) =ᵐ[P]
      matrixIntegralValue (fun a => B (true,a)) (fun a => hB (true,a)) ℱ
        (fun a => hBa (true,a)) (fun a => hind (true,a)) forwardDiffusion continuous_forwardDiffusion
        M hMa hMc r i j T := by
    filter_upwards [hMI r i j T,he] with ω h heω
    exact h.trans (heω T r i j)
  exact source_forcing_uniform_dyadic_moments k B hB ℱ hBa hind
    (fun a b hab s t _ => distinct_increment_indepFun hpath a b hab s t)
    (fun a b _ s t hst => pair_increment_indep_past
      (fun a => (hB a).toIsPreBrownianReal) mB hpath a b hst)
    ν μ M hMa hMc hM0 hMIjoint

end MatrixBougerol.ForcingPolynomialMoments
