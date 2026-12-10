module

public import MatrixBougerol.NaturalNormalizedVariation
public import MatrixBougerol.Equation6LocalUniqueness

/-! The source variation formula, its actual Gamma-natural version, and
unrestricted pathwise uniqueness in the continuous Hermitian canonical-local
natural-driver class. No uniqueness in law or main Bougerol identity is asserted. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators Matrix.Norms.L2Operator
open LaguerreGeneral.Internal
open MatrixBougerol.FiniteBrownianFiltration MatrixBougerol.MatrixItoProduct
open MatrixBougerol.JointSourceMatrices MatrixBougerol.VariationProcess
open MatrixBougerol.VariationCoefficients MatrixBougerol.VariationRegularity
open MatrixBougerol.GammaProcess MatrixBougerol.VariationIto
open MatrixBougerol.VariationSDEConstruction
open MatrixBougerol.NormalizedVariationL2Construction
open MatrixBougerol.Equation6L2Uniqueness MatrixBougerol.NaturalFiltrationItoTransfer
open MatrixBougerol.NaturalNormalizedVariation MatrixBougerol.Equation6LocalUniqueness

namespace MatrixBougerol.UniqueNaturalVariation

/-- Closed source construction and unrestricted natural-driver pathwise
uniqueness for the explicit variation formula. Only the original Brownian
model, arbitrary complex s and deterministic Hermitian start are inputs. -/
theorem exists_unique_natural_normalized_variation_solution
    {Ω n : Type*} [Fintype n] [DecidableEq n]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : (Bool × (n × n × Bool)) → ℝ≥0 → Ω → ℝ)
    (hB : ∀ a, IsBrownianReal (B a) P) (mB : ∀ a t, Measurable (B a t))
    (hpath : iIndepFun (fun a ω t => B a t ω) P)
    (s : ℂ) (X₀ : Matrix n n ℂ) (hX₀ : X₀.IsHermitian) :
    let ℱ := naturalFiltration mB
    let hBa := stronglyAdapted_coordinate mB
    let hind := driver_increment_indep_past B hB mB hpath
    ∃ M K : ℝ≥0 → Ω → Matrix n n ℂ,
    ∃ hMa : StronglyAdapted ℱ M,
    ∃ hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω),
    let X := variationProcess (fun a => hB (false,a)) ℱ (fun a => hBa (false,a))
      (fun a => hind (false,a)) M (Real.sqrt 2 * s.im) hMa hMc X₀ K
    ∃ hXa : StronglyAdapted ℱ X,
    ∃ hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω),
    let Γ := gammaCoordinate hB ℱ hBa hind X hXa hXc
    ∃ hΓ : ∀ u, IsBrownianReal (Γ u) P,
    ∃ hΓi : ∀ u v w, v ≤ w → Indep
      (MeasurableSpace.comap (fun ω => Γ u w ω - Γ u v ω) inferInstance) (ℱ v) P,
    ∃ mΓ : ∀ u t, Measurable (Γ u t),
    ∃ Y : ℝ≥0 → Ω → Matrix n n ℂ,
    ∃ hYa : StronglyAdapted (naturalFiltration mΓ) Y,
    ∃ hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω),
      IsGaussianProcess (fun p : Σ _ : n × n × Bool, ℝ≥0 => Γ p.1 p.2) P ∧
      iIndepFun (fun u ω t => Γ u t ω) P ∧
      (∀ t ω, (Y t ω).IsHermitian) ∧
      (Y 0 =ᵐ[P] fun _ => X₀) ∧
      (∀ t, MemLp (Y t) 2 P) ∧
      finitePrefixSecondMoment P Y ∧
      (∀ᵐ ω ∂P, ∀ t, Y t ω = X t ω) ∧
      (∀ᵐ ω ∂P, M 0 ω = 1 ∧ K 0 ω = 1) ∧
      (∀ᵐ ω ∂P, ∀ t,
        IsUnit (M t ω) ∧ K t ω = (M t ω)⁻¹ ∧
        Y t ω = (M t ω)⁻¹ * interiorProcess (fun a => hB (false,a)) ℱ
          (fun a => hBa (false,a)) (fun a => hind (false,a)) M
          (Real.sqrt 2 * s.im) hMa hMc X₀ t ω * ((M t ω)⁻¹)ᴴ) ∧
      (∀ r i j T, (fun ω => matrixEntryCoordinate M r i j T ω -
        matrixEntryCoordinate M r i j 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
          matrixEntryCoordinate (fun t ω => (s.re + (Fintype.card n : ℝ) / 2) • M t ω)
            r i j u.toNNReal ω) =ᵐ[P]
        matrixIntegralValue (fun a => B (true,a)) (fun a => hB (true,a)) ℱ
          (fun a => hBa (true,a)) (fun a => hind (true,a))
          forwardDiffusion continuous_forwardDiffusion M hMa hMc r i j T) ∧
      (∀ᵐ ω ∂P, ∀ T r i j,
        matrixEntryCoordinate Y r i j T ω - matrixEntryCoordinate Y r i j 0 ω -
        (∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate
          (fun t ω => SDECoefficients.drift s (Y t ω)) r i j u.toNNReal ω) =
        equation6ItoSum hΓ (naturalFiltration mΓ) (stronglyAdapted_coordinate mΓ)
          (natural_increment_indep mΓ ℱ
            (fun u => (gammaCoordinate_spec hB ℱ hBa hind X hXa hXc u).1) hΓi)
          Y hYa hYc r i j T ω) ∧
      (∀ (Z : ℝ≥0 → Ω → Matrix n n ℂ)
        (hZa : StronglyAdapted (naturalFiltration mΓ) Z)
        (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
        (_hZH : ∀ᵐ ω ∂P, ∀ t, (Z t ω).IsHermitian)
        (_hZ0 : Z 0 =ᵐ[P] fun _ => X₀)
        (_hZI : ∀ r i j T, (fun ω => matrixEntryCoordinate Z r i j T ω -
          matrixEntryCoordinate Z r i j 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
            matrixEntryCoordinate (fun t ω => SDECoefficients.drift s (Z t ω))
              r i j u.toNNReal ω) =ᵐ[P]
          equation6ItoSum hΓ (naturalFiltration mΓ) (stronglyAdapted_coordinate mΓ)
            (natural_increment_indep mΓ ℱ
              (fun u => (gammaCoordinate_spec hB ℱ hBa hind X hXa hXc u).1) hΓi)
            Z hZa hZc r i j T),
        ∀ᵐ ω ∂P, ∀ t, Z t ω = Y t ω) := by
  dsimp only
  obtain ⟨M, K, hMa, hMc, hXa, hXc, hΓ, hΓi, mΓ, Y, hYa, hYc,
    hG, hI, hYH, hY0, hY2, hYcap, hYX, hMK0, hformula, hMres, hYI⟩ :=
    exists_natural_normalized_variation_solution B hB mB hpath s X₀ hX₀
  let ℱ := naturalFiltration mB
  let hBa := stronglyAdapted_coordinate mB
  let hind := driver_increment_indep_past B hB mB hpath
  let X := variationProcess (fun a => hB (false,a)) ℱ (fun a => hBa (false,a))
    (fun a => hind (false,a)) M (Real.sqrt 2 * s.im) hMa hMc X₀ K
  let Γ := gammaCoordinate hB ℱ hBa hind X hXa hXc
  refine ⟨M, K, hMa, hMc, hXa, hXc, hΓ, hΓi, mΓ, Y, hYa, hYc,
    hG, hI, hYH, hY0, hY2, hYcap, hYX, hMK0, hformula, hMres, hYI, ?_⟩
  intro Z hZa hZc hZH hZ0 hZI
  exact natural_equation6_pathwise_unique Γ hΓ mΓ hI s X₀ Z Y hZa hYa hZc hYc hZH
    (Eventually.of_forall fun ω t => hYH t ω) hZ0 hY0 hZI
    (fun r i j T => hYI.mono fun _ h => h T r i j)

end MatrixBougerol.UniqueNaturalVariation
