module

public import MatrixBougerol.WNaturalVariationConstruction
public import MatrixBougerol.NormalizedVariationConstruction
public import MatrixBougerol.GammaBrownian
public import MatrixBougerol.MatrixRotationSubstitution

/-!
# Constructed variation process with its actual Brownian Gamma driver

This is an existence theorem for the literal variation expression satisfying
the normalized square-root equation in the full W/B filtration. Strong
wellposedness for a prescribed Gamma and the law identification remain
separate results; no such uniqueness or natural-Gamma adaptation is asserted.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal
open MatrixBougerol.FiniteBrownianFiltration MatrixBougerol.MatrixItoProduct
open MatrixBougerol.JointSourceMatrices MatrixBougerol.VariationProcess
open MatrixBougerol.VariationCoefficients MatrixBougerol.VariationRegularity
open MatrixBougerol.VariationSDEConstruction MatrixBougerol.VariationIto
open MatrixBougerol.GammaProcess MatrixBougerol.GammaBrownian
open MatrixBougerol.MatrixRotationSubstitution

open MatrixBougerol.WNaturalVariationConstruction

namespace MatrixBougerol.WNaturalVariationConstructionNormalized

variable {Ω n : Type*} [Fintype n] [DecidableEq n] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- Actual source construction of M, its inverse, the variation expression X,
and the independent Brownian real coordinates of Gamma. The returned X solves
the normalized square-root SDE in the full joint filtration, with no solution,
inverse, spectral martingale, Gaussian, covariance, or moment input premise. -/
theorem exists_W_natural_normalized_variation_solution
    (B : (Bool × (n × n × Bool)) → ℝ≥0 → Ω → ℝ)
    (hB : ∀ a, IsBrownianReal (B a) P) (mB : ∀ a t, Measurable (B a t))
    (hpath : iIndepFun (fun a ω t => B a t ω) P)
    (ν μ : ℝ) (X₀ : Matrix n n ℂ) (hX₀ : X₀.IsHermitian) :
    let ℱ := naturalFiltration mB
    let hBa := stronglyAdapted_coordinate mB
    let hind := driver_increment_indep_past B hB mB hpath
    ∃ M K : ℝ≥0 → Ω → Matrix n n ℂ,
    ∃ _hMW : StronglyAdapted (naturalFiltration (fun a t => mB (true,a) t)) M,
    ∃ _hKW : StronglyAdapted (naturalFiltration (fun a t => mB (true,a) t)) K,
    ∃ hMa : StronglyAdapted ℱ M,
    ∃ hKa : StronglyAdapted ℱ K,
    ∃ hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω),
    ∃ hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω),
    let X := variationProcess (fun a => hB (false,a)) ℱ (fun a => hBa (false,a))
      (fun a => hind (false,a)) M μ hMa hMc X₀ K
    ∃ hXa : StronglyAdapted ℱ X,
    ∃ hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω),
    ∃ hΓ : ∀ u, IsBrownianReal (gammaCoordinate hB ℱ hBa hind X hXa hXc u) P,
    ∃ hΓi : ∀ u s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω =>
      gammaCoordinate hB ℱ hBa hind X hXa hXc u t ω -
      gammaCoordinate hB ℱ hBa hind X hXa hXc u s ω) inferInstance) (ℱ s) P,
      IsGaussianProcess (fun p : Σ _ : n × n × Bool, ℝ≥0 => fun ω =>
        gammaCoordinate hB ℱ hBa hind X hXa hXc p.1 p.2 ω) P ∧
      iIndepFun (fun u ω t => gammaCoordinate hB ℱ hBa hind X hXa hXc u t ω) P ∧
      (∀ v w, v ≤ w → Indep (MeasurableSpace.comap (fun ω u =>
        gammaCoordinate hB ℱ hBa hind X hXa hXc u w ω -
        gammaCoordinate hB ℱ hBa hind X hXa hXc u v ω) inferInstance) (ℱ v) P) ∧
      (∀ᵐ ω ∂P, M 0 ω = 1 ∧ K 0 ω = 1 ∧ X 0 ω = X₀ ∧
        gammaProcess hB ℱ hBa hind X hXa hXc 0 ω = 0) ∧
      (∀ᵐ ω ∂P, ∀ t,
        (IsUnit (M t ω) ∧ M t ω * K t ω = 1 ∧ K t ω * M t ω = 1 ∧
          K t ω = (M t ω)⁻¹ ∧ (K t ω)ᴴ = ((M t ω)ᴴ)⁻¹) ∧
        (X t ω).IsHermitian ∧
        X t ω = (M t ω)⁻¹ * interiorProcess (fun a => hB (false,a)) ℱ
          (fun a => hBa (false,a)) (fun a => hind (false,a)) M μ hMa hMc X₀ t ω * ((M t ω)⁻¹)ᴴ) ∧
      (∀ r i j T, (fun ω => matrixEntryCoordinate M r i j T ω - matrixEntryCoordinate M r i j 0 ω -
        ∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate (fun t ω => ν • M t ω) r i j u.toNNReal ω) =ᵐ[P]
        matrixIntegralValue (fun a => B (true,a)) (fun a => hB (true,a)) ℱ
          (fun a => hBa (true,a)) (fun a => hind (true,a))
          forwardDiffusion continuous_forwardDiffusion M hMa hMc r i j T) ∧
      (∀ r i j T, (fun ω => matrixEntryCoordinate K r i j T ω - matrixEntryCoordinate K r i j 0 ω -
        ∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate (fun t ω => (-ν) • K t ω) r i j u.toNNReal ω) =ᵐ[P]
        matrixIntegralValue (fun a => B (true,a)) (fun a => hB (true,a)) (naturalFiltration mB)
          (W_adapted mB) (W_increment_indep_past hB mB hpath)
          inverseDiffusion continuous_inverseDiffusion K hKa hKc r i j T) ∧
      (∀ r i j T, (fun ω => matrixEntryCoordinate (fun t ω => (K t ω)ᴴ) r i j T ω -
        matrixEntryCoordinate (fun t ω => (K t ω)ᴴ) r i j 0 ω -
        ∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate (fun t ω => (-ν) • (K t ω)ᴴ) r i j u.toNNReal ω) =ᵐ[P]
        matrixIntegralValue (fun a => B (true,a)) (fun a => hB (true,a)) (naturalFiltration mB)
          (W_adapted mB) (W_increment_indep_past hB mB hpath)
          adjointInverseDiffusion continuous_adjointInverseDiffusion (fun t ω => (K t ω)ᴴ)
          (fun t => continuous_adjoint.comp_stronglyMeasurable (hKa t))
          (hKc.mono fun _ hc => continuous_adjoint.comp hc) r i j T) ∧
      (∀ᵐ ω ∂P, ∀ T r i j,
        matrixEntryCoordinate X r i j T ω - matrixEntryCoordinate X r i j 0 ω =
        (∫ u in Ioc (0 : ℝ) (T : ℝ),
          matrixEntryCoordinate (fun t ω => sourceDrift ν μ (X t ω)) r i j u.toNNReal ω) +
        ∑ u, continuousLocalIto (hΓ u) ℱ
          (gammaCoordinate_spec hB ℱ hBa hind X hXa hXc u).1 (hΓi u)
          (matrixEntryCoordinate (fun t ω => equation6Coefficient (X t ω) u) r i j)
          (equation6_coordinate_adapted ℱ X hXa u r i j)
          (equation6_coordinate_continuous X hXc u r i j) T ω) := by
  dsimp only
  let ℱ := naturalFiltration mB
  have hBa : ∀ a, StronglyAdapted ℱ (B a) := stronglyAdapted_coordinate mB
  have hind := driver_increment_indep_past B hB mB hpath
  have hc a b (hab : a ≠ b) s t (_ : s ≤ t) := distinct_increment_indepFun hpath a b hab s t
  have hj a b (_ : a ≠ b) s t (hst : s ≤ t) := pair_increment_indep_past
    (fun a => (hB a).toIsPreBrownianReal) mB hpath a b hst
  obtain ⟨M, K, hMW, hKW, hMa, hKa, hMc, hKc, hXa, hXc, hinit, hinv, hMres, hKres, hKadjres, hXI⟩ :=
    exists_W_natural_variation_solution B hB mB hpath ν μ X₀ hX₀
  let X := variationProcess (fun a => hB (false,a)) ℱ (fun a => hBa (false,a))
    (fun a => hind (false,a)) M μ hMa hMc X₀ K
  have hXH : ∀ᵐ ω ∂P, ∀ t, (X t ω).IsHermitian := hinv.mono fun _ h t => (h t).2.1
  obtain ⟨hG, hΓ, hI⟩ := gammaBrownian_family hB ℱ hBa hind hc hj X hXa hXc
  have hΓi u s t (hst : s ≤ t) :=
    gammaCoordinate_increment_indep_past hB ℱ hBa hind hc hj X hXa hXc u hst
  have hΓvec v w (hvw : v ≤ w) : Indep (MeasurableSpace.comap (fun ω u =>
      gammaCoordinate hB ℱ hBa hind X hXa hXc u w ω -
      gammaCoordinate hB ℱ hBa hind X hXa hXc u v ω) inferInstance) (ℱ v) P :=
    (gammaVector_increment_law_and_indep hB ℱ hBa hind hc hj X hXa hXc hvw).2
  have hsub := matrix_rotation_substitution hB ℱ hBa hind X hXa hXc hΓ hΓi hXH
  have hΓzero := (gammaProcess_spec hB ℱ hBa hind X hXa hXc).2
  refine ⟨M, K, hMW, hKW, hMa, hKa, hMc, hKc, hXa, hXc, hΓ, hΓi, hG, hI, hΓvec, ?_, hinv, hMres, hKres, hKadjres, ?_⟩
  · filter_upwards [hinit, hΓzero] with ω hi hg
    exact ⟨hi.1, hi.2.1, hi.2.2, hg.2⟩
  · filter_upwards [hXI, hsub] with ω hx hs
    intro T r i j
    exact (hx T r i j).trans (congrArg (fun z : ℝ =>
      (∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate
        (fun t ω => sourceDrift ν μ (X t ω)) r i j u.toNNReal ω) + z) (hs T r i j).symm)

end MatrixBougerol.WNaturalVariationConstructionNormalized
