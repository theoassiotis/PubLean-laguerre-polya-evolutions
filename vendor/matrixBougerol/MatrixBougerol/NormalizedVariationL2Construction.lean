module

public import MatrixBougerol.NormalizedVariationConstruction
public import MatrixBougerol.VariationMoments
public import MatrixBougerol.Equation6L2Uniqueness

/-!
Closed construction of the literal variation expression, its genuine Gamma
Brownian driver, and its produced finite-prefix expected-L² state class.
The final canonical residual is exactly the source equation-(6) interface.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators Matrix.Norms.L2Operator
open LaguerreGeneral.Internal
open MatrixBougerol.FiniteBrownianFiltration MatrixBougerol.MatrixItoProduct
open MatrixBougerol.JointSourceMatrices MatrixBougerol.VariationProcess
open MatrixBougerol.VariationCoefficients MatrixBougerol.VariationRegularity
open MatrixBougerol.VariationIto MatrixBougerol.GammaProcess
open MatrixBougerol.VariationSDEConstruction
open MatrixBougerol.NormalizedVariationConstruction MatrixBougerol.VariationMoments
open MatrixBougerol.Equation6L2Uniqueness

namespace MatrixBougerol.NormalizedVariationL2Construction

/-- A genuine uniform finite-prefix expected squared operator-norm bound. -/
def finitePrefixSecondMoment {Ω n : Type*} [Fintype n] [DecidableEq n]
    {mΩ : MeasurableSpace Ω} (P : Measure Ω) (X : ℝ≥0 → Ω → Matrix n n ℂ) : Prop :=
  ∀ T : ℝ≥0, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ≥0, t ≤ T → (∫ ω, ‖X t ω‖ ^ 2 ∂P) ≤ C

set_option backward.isDefEq.respectTransparency false in
/-- All solution, inverse, Brownian, moment, and canonical-equation outputs
are produced from the original independent Brownian family and Hermitian
initial matrix. No regularity or moment premise is imposed on a candidate. -/
theorem exists_normalized_variation_l2_solution
    {Ω n : Type*} [Fintype n] [DecidableEq n] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : (Bool × (n × n × Bool)) → ℝ≥0 → Ω → ℝ)
    (hB : ∀ a, IsBrownianReal (B a) P) (mB : ∀ a t, Measurable (B a t))
    (hpath : iIndepFun (fun a ω t => B a t ω) P)
    (s : ℂ) (X₀ : Matrix n n ℂ) (hX₀ : X₀.IsHermitian) :
    let ℱ := naturalFiltration mB
    let hBa := stronglyAdapted_coordinate mB
    let hind := driver_increment_indep_past B hB mB hpath
    ∃ M K : ℝ≥0 → Ω → Matrix n n ℂ,
    ∃ hMa : StronglyAdapted ℱ M,
    ∃ _hKa : StronglyAdapted ℱ K,
    ∃ hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω),
    ∃ _hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω),
    let X := variationProcess (fun a => hB (false,a)) ℱ (fun a => hBa (false,a))
      (fun a => hind (false,a)) M (Real.sqrt 2 * s.im) hMa hMc X₀ K
    ∃ hXa : StronglyAdapted ℱ X,
    ∃ hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω),
    ∃ hΓ : ∀ u, IsBrownianReal (gammaCoordinate hB ℱ hBa hind X hXa hXc u) P,
    ∃ hΓi : ∀ u v w, v ≤ w → Indep (MeasurableSpace.comap (fun ω =>
      gammaCoordinate hB ℱ hBa hind X hXa hXc u w ω -
      gammaCoordinate hB ℱ hBa hind X hXa hXc u v ω) inferInstance) (ℱ v) P,
      IsGaussianProcess (fun p : Σ _ : n × n × Bool, ℝ≥0 => fun ω =>
        gammaCoordinate hB ℱ hBa hind X hXa hXc p.1 p.2 ω) P ∧
      iIndepFun (fun u ω t => gammaCoordinate hB ℱ hBa hind X hXa hXc u t ω) P ∧
      (∀ᵐ ω ∂P, M 0 ω = 1 ∧ K 0 ω = 1 ∧ X 0 ω = X₀ ∧
        gammaProcess hB ℱ hBa hind X hXa hXc 0 ω = 0) ∧
      (∀ᵐ ω ∂P, ∀ t,
        (IsUnit (M t ω) ∧ M t ω * K t ω = 1 ∧ K t ω * M t ω = 1 ∧
          K t ω = (M t ω)⁻¹ ∧ (K t ω)ᴴ = ((M t ω)ᴴ)⁻¹) ∧
        (X t ω).IsHermitian ∧
        X t ω = (M t ω)⁻¹ * interiorProcess (fun a => hB (false,a)) ℱ
          (fun a => hBa (false,a)) (fun a => hind (false,a)) M (Real.sqrt 2 * s.im) hMa hMc X₀ t ω * ((M t ω)⁻¹)ᴴ) ∧
      (∀ r i j T, (fun ω => matrixEntryCoordinate M r i j T ω - matrixEntryCoordinate M r i j 0 ω -
        ∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate (fun t ω => (s.re + (Fintype.card n : ℝ) / 2) • M t ω) r i j u.toNNReal ω) =ᵐ[P]
        matrixIntegralValue (fun a => B (true,a)) (fun a => hB (true,a)) ℱ
          (fun a => hBa (true,a)) (fun a => hind (true,a))
          forwardDiffusion continuous_forwardDiffusion M hMa hMc r i j T) ∧
      (∀ t, MemLp (X t) 2 P) ∧
      finitePrefixSecondMoment P X ∧
      (∀ᵐ ω ∂P, ∀ T r i j,
        matrixEntryCoordinate X r i j T ω - matrixEntryCoordinate X r i j 0 ω -
        (∫ u in Ioc (0 : ℝ) (T : ℝ),
          matrixEntryCoordinate (fun t ω => SDECoefficients.drift s (X t ω)) r i j u.toNNReal ω) =
        equation6ItoSum hΓ ℱ (fun u => (gammaCoordinate_spec hB ℱ hBa hind X hXa hXc u).1)
          hΓi X hXa hXc r i j T ω) := by
  dsimp only
  let ν := s.re + (Fintype.card n : ℝ) / 2
  let μ := Real.sqrt 2 * s.im
  let ℱ := naturalFiltration mB
  let hBa := stronglyAdapted_coordinate mB
  let hind := driver_increment_indep_past B hB mB hpath
  obtain ⟨M, K, hMa, hKa, hMc, hKc, hXa, hXc, hΓ, hΓi,
    hG, hI, hinit, hinv, hMres, hXI⟩ :=
    exists_normalized_variation_solution B hB mB hpath ν μ X₀ hX₀
  let X := variationProcess (fun a => hB (false,a)) ℱ (fun a => hBa (false,a))
    (fun a => hind (false,a)) M μ hMa hMc X₀ K
  have hM0 : ∀ᵐ ω ∂P, M 0 ω = 1 := hinit.mono fun _ h => h.1
  have hKM : ∀ᵐ ω ∂P, ∀ t, K t ω * M t ω = 1 := hinv.mono fun _ h t => (h t).1.2.2.1
  obtain ⟨hX2, hXcap⟩ := variation_uniformL2 B hB mB hpath ν μ X₀ hX₀ M K hMa hMc hM0 hKM hMres
  refine ⟨M, K, hMa, hKa, hMc, hKc, hXa, hXc, hΓ, hΓi,
    hG, hI, hinit, hinv, hMres, hX2, hXcap, ?_⟩
  filter_upwards [hXI, hinv] with ω hx hi
  intro T r i j
  have hd : (fun u : ℝ => matrixEntryCoordinate (fun t ω => sourceDrift ν μ (X t ω))
        r i j u.toNNReal ω) = fun u => matrixEntryCoordinate
        (fun t ω => SDECoefficients.drift s (X t ω)) r i j u.toNNReal ω := by
      funext u
      have he := sourceDrift_eq_equation6 s (X u.toNNReal ω) (hi u.toNNReal).2.1
      exact congrArg (fun A : Matrix n n ℂ => if r then (A i j).im else (A i j).re) he
  have h := hx T r i j
  change matrixEntryCoordinate X r i j T ω - matrixEntryCoordinate X r i j 0 ω = _ at h
  rw [hd] at h
  change _ - _ - _ = _
  exact (sub_eq_iff_eq_add.mpr (h.trans (add_comm _ _)))

end MatrixBougerol.NormalizedVariationL2Construction
