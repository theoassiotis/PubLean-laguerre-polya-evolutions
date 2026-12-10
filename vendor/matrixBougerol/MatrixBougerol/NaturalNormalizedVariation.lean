module

public import MatrixBougerol.NormalizedVariationL2Construction
public import MatrixBougerol.Equation6StrongVersion

/-!
# A driver-natural version of the source variation formula

Starting only from the independent W/B Brownian model, construct the literal
variation expression, its actual Brownian Gamma, and an indistinguishable
Gamma-natural solution of equation (6). State moments are proved internally.
Uniqueness in the unrestricted continuous-local class and uniqueness in law
are not assertions of this existence theorem.
-/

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
open MatrixBougerol.Equation6StrongVersion MatrixBougerol.Equation6L2Uniqueness
open MatrixBougerol.NaturalFiltrationItoTransfer

namespace MatrixBougerol.NaturalNormalizedVariation

/-- The source variation formula has a genuine Gamma-natural strong version,
for every complex parameter and deterministic Hermitian start. All Brownian,
inverse, state-moment, and integral-equation data are constructed. The output
version, rather than the raw expression on exceptional paths, is natural-adapted. -/
theorem exists_natural_normalized_variation_solution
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
          Y hYa hYc r i j T ω) := by
  dsimp only
  let ν := s.re + (Fintype.card n : ℝ) / 2
  let μ := Real.sqrt 2 * s.im
  let ℱ := naturalFiltration mB
  let hBa := stronglyAdapted_coordinate mB
  let hind := driver_increment_indep_past B hB mB hpath
  obtain ⟨M, K, hMa, hKa, hMc, hKc, hXa, hXc, hΓ, hΓi,
    hG, hI, hinit, hinv, hMres, hX2, hXcap, hXE⟩ :=
    exists_normalized_variation_l2_solution B hB mB hpath s X₀ hX₀
  let X := variationProcess (fun a => hB (false,a)) ℱ (fun a => hBa (false,a))
    (fun a => hind (false,a)) M μ hMa hMc X₀ K
  let Γ := gammaCoordinate hB ℱ hBa hind X hXa hXc
  have hΓa u : StronglyAdapted ℱ (Γ u) :=
    (gammaCoordinate_spec hB ℱ hBa hind X hXa hXc u).1
  have mΓ u t : Measurable (Γ u t) := ((hΓa u t).mono (ℱ.le t)).measurable
  have hXH : ∀ᵐ ω ∂P, ∀ t, (X t ω).IsHermitian := hinv.mono fun _ h t => (h t).2.1
  have hX0 : X 0 =ᵐ[P] fun _ => X₀ := hinit.mono fun _ h => h.2.2.1
  obtain ⟨Y, hYa, hYc, hYH, hY0, hY2, hYcap, hYI, hYX⟩ :=
    exists_natural_strong_version Γ hΓ mΓ hI ℱ hΓa hΓi s X₀ hX₀ X hXa hXc hXH hX0 hX2 hXcap hXE
  refine ⟨M, K, hMa, hMc, hXa, hXc, hΓ, hΓi, mΓ, Y, hYa, hYc,
    hG, hI, hYH, hY0, hY2, hYcap, hYX, ?_, ?_, hMres, hYI⟩
  · exact hinit.mono fun _ h => ⟨h.1, h.2.1⟩
  · filter_upwards [hinv, hYX] with ω hi he
    intro t
    exact ⟨(hi t).1.1, (hi t).1.2.2.2.1, (he t).trans (hi t).2.2⟩

end MatrixBougerol.NaturalNormalizedVariation
