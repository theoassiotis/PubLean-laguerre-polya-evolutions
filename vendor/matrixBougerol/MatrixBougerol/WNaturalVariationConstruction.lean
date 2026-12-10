module

public import MatrixBougerol.WNaturalVariationConstructionMatrices
public import MatrixBougerol.VariationSDEConstruction

/-! Literal variation solutions whose M and K are exactly adapted to the
own W-natural filtration, with actual matrix equations transferred to W/B. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal
open MatrixBougerol.FiniteBrownianFiltration MatrixBougerol.MatrixItoProduct
open MatrixBougerol.JointSourceMatrices MatrixBougerol.VariationProcess
open MatrixBougerol.VariationCoefficients MatrixBougerol.VariationRegularity
open MatrixBougerol.VariationSDEConstruction MatrixBougerol.VariationIto
open MatrixBougerol.VariationInputEquations MatrixBougerol.NaturalFiltrationItoTransfer
open MatrixBougerol.WNaturalVariationConstructionMatrices

namespace MatrixBougerol.WNaturalVariationConstruction

variable {Ω n : Type*} [Fintype n] [DecidableEq n] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]

omit [DecidableEq n] in
theorem matrixIntegralValue_natural_transfer
    (W : (n × n × Bool) → ℝ≥0 → Ω → ℝ) (hW : ∀ a, IsBrownianReal (W a) P)
    (mW : ∀ a t, Measurable (W a t)) (ℱ : Filtration ℝ≥0 mΩ)
    (hWa : ∀ a, StronglyAdapted ℱ (W a))
    (hWi : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => W a t ω-W a s ω) inferInstance) (ℱ s) P)
    (σ : (n × n × Bool) → Matrix n n ℂ → Matrix n n ℂ) (hσ : ∀ a, Continuous (σ a))
    (A : ℝ≥0 → Ω → Matrix n n ℂ) (hAa : StronglyAdapted (naturalFiltration mW) A)
    (hAc : ∀ᵐ ω ∂P, Continuous (fun t => A t ω)) :
    ∀ᵐ ω ∂P, ∀ T r i j,
      matrixIntegralValue W hW (naturalFiltration mW) (stronglyAdapted_coordinate mW)
        (natural_increment_indep mW ℱ hWa hWi) σ hσ A hAa hAc r i j T ω =
      matrixIntegralValue W hW ℱ hWa hWi σ hσ A
        (stronglyAdapted_transfer mW ℱ hWa A hAa) hAc r i j T ω := by
  have he r i j := finite_sum_transfer hW mW ℱ hWa hWi
    (fun a => matrixEntryCoordinate (fun t ω => σ a (A t ω)) r i j)
    (fun a t => ((continuous_entry r i j).comp (hσ a)).comp_stronglyMeasurable (hAa t))
    (fun a => hAc.mono fun _ hc => ((continuous_entry r i j).comp (hσ a)).comp hc)
  filter_upwards [ae_all_iff.mpr (fun r => ae_all_iff.mpr (fun i => ae_all_iff.mpr (he r i)))] with ω hω
  exact fun T r i j => hω r i j T

theorem exists_W_natural_variation_solution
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
        coordinateItoSum hB ℱ hBa hind (fun q t ω => sourceDiffusion (X t ω) q)
          (fun q t => (continuous_sourceDiffusion q).comp_stronglyMeasurable (hXa t))
          (fun q => hXc.mono fun _ hc => (continuous_sourceDiffusion q).comp hc) r i j T ω) := by
  dsimp only
  let ℱ := naturalFiltration mB
  have hBa : ∀ a, StronglyAdapted ℱ (B a) := stronglyAdapted_coordinate mB
  have hind := driver_increment_indep_past B hB mB hpath
  let W := fun a => B (true,a)
  let hW := fun a => hB (true,a)
  let mW := fun a t => mB (true,a) t
  have hpathW : iIndepFun (fun a ω t => W a t ω) P :=
    hpath.precomp (g := fun a : n × n × Bool => (true,a))
      (fun _ _ h => (Prod.mk.inj h).2)
  obtain ⟨M, K, hMW, hKW, hMc, hKc, hinit, hinv, hMresW, hKresW, hKadjresW⟩ :=
    exists_W_natural_source_matrices W hW mW hpathW ν
  have hMa : StronglyAdapted ℱ M := stronglyAdapted_transfer mW ℱ (W_adapted mB) M hMW
  have hKa : StronglyAdapted ℱ K := stronglyAdapted_transfer mW ℱ (W_adapted mB) K hKW
  have hMt := matrixIntegralValue_natural_transfer W hW mW ℱ (W_adapted mB)
    (W_increment_indep_past hB mB hpath) forwardDiffusion continuous_forwardDiffusion M hMW hMc
  have hKt := matrixIntegralValue_natural_transfer W hW mW ℱ (W_adapted mB)
    (W_increment_indep_past hB mB hpath) inverseDiffusion continuous_inverseDiffusion K hKW hKc
  have hKAt := matrixIntegralValue_natural_transfer W hW mW ℱ (W_adapted mB)
    (W_increment_indep_past hB mB hpath) adjointInverseDiffusion continuous_adjointInverseDiffusion
    (fun t ω => (K t ω)ᴴ)
    (fun t => continuous_adjoint.comp_stronglyMeasurable (hKW t))
    (hKc.mono fun _ hc => continuous_adjoint.comp hc)
  have hMres r i j T := (hMresW r i j T).trans (hMt.mono fun _ h => h T r i j)
  have hKres r i j T := (hKresW r i j T).trans (hKt.mono fun _ h => h T r i j)
  have hKadjres r i j T := (hKadjresW r i j T).trans (hKAt.mono fun _ h => h T r i j)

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
  refine ⟨M, K, hMW, hKW, hMa, hKa, hMc, hKc, hXa, hXc, ?_, ?_, hMres, hKres, hKadjres, ?_⟩
  · filter_upwards [hinit, hXspec.2] with ω hi hx
    exact ⟨hi.1, hi.2, hx.2.1⟩
  · filter_upwards [hinv, hXspec.2, hformula] with ω hi hx hf
    intro t
    exact ⟨hi t, hx.2.2 t, hf t⟩
  · exact hXI


end MatrixBougerol.WNaturalVariationConstruction
