module

public import MatrixBougerol.JointSourceMatrices
public import MatrixBougerol.VariationProcess
public import MatrixBougerol.VariationInputEquations

/-!
# The actual unsquared-noise variation SDE

The matrices and the interior integral are constructed from the given joint
Brownian model. The two genuine matrix products give the intermediate SDE
on printed page 7, before the paper introduces the normalized Gamma noise.
No solution, inverse, stochastic product, or moment conclusion is assumed.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal
open MatrixBougerol.FiniteBrownianFiltration
open MatrixBougerol.MatrixItoProduct
open MatrixBougerol.JointSourceMatrices
open MatrixBougerol.VariationCoefficients MatrixBougerol.VariationRegularity
open MatrixBougerol.VariationProcess MatrixBougerol.VariationIto
open MatrixBougerol.VariationInputEquations

namespace MatrixBougerol.VariationSDEConstruction

variable {Ω n : Type*} [Fintype n] [DecidableEq n] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- Every real coordinate is Brownian relative to the full joint natural past. -/
theorem driver_increment_indep_past
    (B : (Bool × (n × n × Bool)) → ℝ≥0 → Ω → ℝ)
    (hB : ∀ a, IsBrownianReal (B a) P) (mB : ∀ a t, Measurable (B a t))
    (hpath : iIndepFun (fun a ω t => B a t ω) P)
    (a : Bool × (n × n × Bool)) (s t : ℝ≥0) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance)
      (naturalFiltration mB s) P :=
  coordinate_increment_indep_past (fun a => (hB a).toIsPreBrownianReal) mB hpath a hst

/-- Closed construction of the variation expression and its actual canonical
unsquared-noise SDE. True-tag coordinates drive W and false-tag coordinates B.
The drift parameters are arbitrary reals and the initial matrix is any
deterministic Hermitian matrix. This is the intermediate equation in the proof
of Proposition 2.3, not the normalized equation (6) or an equality in law. -/
theorem exists_variation_solution
    (B : (Bool × (n × n × Bool)) → ℝ≥0 → Ω → ℝ)
    (hB : ∀ a, IsBrownianReal (B a) P) (mB : ∀ a t, Measurable (B a t))
    (hpath : iIndepFun (fun a ω t => B a t ω) P)
    (ν μ : ℝ) (X₀ : Matrix n n ℂ) (hX₀ : X₀.IsHermitian) :
    let ℱ := naturalFiltration mB
    let hBa := stronglyAdapted_coordinate mB
    let hind := driver_increment_indep_past B hB mB hpath
    ∃ M K : ℝ≥0 → Ω → Matrix n n ℂ,
    ∃ hMa : StronglyAdapted ℱ M,
    ∃ _hKa : StronglyAdapted ℱ K,
    ∃ hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω),
    ∃ _hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω),
    let X := variationProcess (fun a => hB (false,a)) ℱ (fun a => hBa (false,a))
      (fun a => hind (false,a)) M μ hMa hMc X₀ K
    ∃ hXa : StronglyAdapted ℱ X,
    ∃ hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω),
      (∀ᵐ ω ∂P, M 0 ω = 1 ∧ K 0 ω = 1 ∧ X 0 ω = X₀) ∧
      (∀ᵐ ω ∂P, ∀ t,
        (IsUnit (M t ω) ∧ M t ω * K t ω = 1 ∧ K t ω * M t ω = 1 ∧
          K t ω = (M t ω)⁻¹ ∧ (K t ω)ᴴ = ((M t ω)ᴴ)⁻¹) ∧
        (X t ω).IsHermitian ∧
        X t ω = (M t ω)⁻¹ *
          interiorProcess (fun a => hB (false,a)) ℱ (fun a => hBa (false,a))
            (fun a => hind (false,a)) M μ hMa hMc X₀ t ω * ((M t ω)⁻¹)ᴴ) ∧
      (∀ r i j T, (fun ω => matrixEntryCoordinate M r i j T ω - matrixEntryCoordinate M r i j 0 ω -
        ∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate (fun t ω => ν • M t ω) r i j u.toNNReal ω) =ᵐ[P]
        matrixIntegralValue (fun a => B (true,a)) (fun a => hB (true,a)) ℱ
          (fun a => hBa (true,a)) (fun a => hind (true,a))
          forwardDiffusion continuous_forwardDiffusion M hMa hMc r i j T) ∧
      (∀ᵐ ω ∂P, ∀ T r i j,
        matrixEntryCoordinate X r i j T ω - matrixEntryCoordinate X r i j 0 ω =
        (∫ u in Ioc (0 : ℝ) (T : ℝ),
          matrixEntryCoordinate (fun t ω => sourceDrift ν μ (X t ω)) r i j u.toNNReal ω) +
        coordinateItoSum hB ℱ hBa hind (fun q t ω => sourceDiffusion (X t ω) q)
          (fun q t => (continuous_sourceDiffusion q).comp_stronglyMeasurable (hXa t))
          (fun q => hXc.mono fun _ hc => (continuous_sourceDiffusion q).comp hc) r i j T ω) := by
  dsimp only
  let ℱ := naturalFiltration mB
  have hBa : ∀ a, StronglyAdapted ℱ (B a) := stronglyAdapted_coordinate mB
  have hind := driver_increment_indep_past B hB mB hpath
  obtain ⟨M, K, hMa, hKa, hMc, hKc, hinit, hinv, hMres, hKres, hKadjres⟩ :=
    exists_joint_source_matrices B hB mB hpath ν
  let A := interiorProcess (fun a => hB (false,a)) ℱ (fun a => hBa (false,a))
    (fun a => hind (false,a)) M μ hMa hMc X₀
  let X := variationProcess (fun a => hB (false,a)) ℱ (fun a => hBa (false,a))
    (fun a => hind (false,a)) M μ hMa hMc X₀ K
  have hAspec := interiorProcess_spec (fun a => hB (false,a)) ℱ (fun a => hBa (false,a))
    (fun a => hind (false,a)) M μ hMa hMc X₀ hX₀
  have hAa : StronglyAdapted ℱ A := hAspec.1
  have hAc : ∀ᵐ ω ∂P, Continuous (fun t => A t ω) := hAspec.2.mono fun _ h => h.1
  have hAh : ∀ᵐ ω ∂P, ∀ t, (A t ω).IsHermitian := hAspec.2.mono fun _ h => h.2.2
  have hKM : ∀ᵐ ω ∂P, ∀ t, K t ω * M t ω = 1 :=
    hinv.mono fun _ h t => (h t).2.2.1
  have hK₀ : ∀ᵐ ω ∂P, K 0 ω = 1 := hinit.mono fun _ h => h.2
  have hXspec := variationProcess_spec (fun a => hB (false,a)) ℱ (fun a => hBa (false,a))
    (fun a => hind (false,a)) M μ hMa hMc X₀ hX₀ K hKa hKc hK₀
  have hXa : StronglyAdapted ℱ X := hXspec.1
  have hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) := hXspec.2.mono fun _ h => h.1
  have hformula := variationProcess_eq_inverse_formula (fun a => hB (false,a)) ℱ
    (fun a => hBa (false,a)) (fun a => hind (false,a)) M μ hMa hMc X₀ K hKM
  have hKI := inverse_common_residual B hB ℱ hBa hind ν K hKa hKc hKres
  have hAI := interior_common_residual B hB ℱ hBa hind M μ hMa hMc X₀
  have hKadjI := inverseAdjoint_common_residual B hB ℱ hBa hind ν K hKa hKc hKadjres
  have hXI := variation_two_product_ito B hB ℱ hBa hind
    (fun i j hij s t _ => distinct_increment_indepFun hpath i j hij s t)
    (fun i j _ s t hst => pair_increment_indep_past
      (fun a => (hB a).toIsPreBrownianReal) mB hpath i j hst)
    ν μ K M A hKa hMa hAa hKc hMc hAc hKM hAh hKI hAI hKadjI
  refine ⟨M, K, hMa, hKa, hMc, hKc, hXa, hXc, ?_, ?_, hMres, ?_⟩
  · filter_upwards [hinit, hXspec.2] with ω hi hx
    exact ⟨hi.1, hi.2, hx.2.1⟩
  · filter_upwards [hinv, hXspec.2, hformula] with ω hi hx hf
    intro t
    exact ⟨hi t, hx.2.2 t, hf t⟩
  · exact hXI

end MatrixBougerol.VariationSDEConstruction
