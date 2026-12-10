module

public import MatrixBougerol.MatrixForcingInfiniteLimitIto
public import MatrixBougerol.MatrixForcingInfiniteLimitBounds
public import MatrixBougerol.MatrixInfiniteTimePrimitive
public import MatrixBougerol.MultiplicativeRowEnergySource
public import MatrixBougerol.SourceForcingReversal
public import MatrixBougerol.VariationSDEConstruction

/-! Almost-sure convergence of the literal infinite source forcing integral.
The reusable source theorem derives its decay from the actual native matrix
SDE. The closed constructor takes only the original Brownian model and the
paper's parameter range. No Hua–Pickrell law identification is asserted. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open LaguerreGeneral.Internal
open MatrixBougerol.HermitianForcingIntegral MatrixBougerol.MatrixItoProduct
open MatrixBougerol.MatrixInitialCoefficientItoSum MatrixBougerol.MatrixInitialCoefficientItoSDE
open MatrixBougerol.MatrixForcingInfiniteLimitIto MatrixBougerol.MatrixForcingInfiniteLimitBounds
open MatrixBougerol.RowNormDecayForcingBounds MatrixBougerol.MatrixInfiniteTimePrimitive
open MatrixBougerol.SourceForcingReversal MatrixBougerol.JointSourceMatrices
open MatrixBougerol.FiniteBrownianFiltration MatrixBougerol.NaturalFiltrationItoTransfer
open MatrixBougerol.WNaturalVariationConstructionMatrices MatrixBougerol.MultiplicativeRowEnergy
open MatrixBougerol.Equation6CoordinateLipschitz

namespace MatrixBougerol.MatrixForcingInfiniteLimit

variable {Ω n : Type*} [Fintype n] [DecidableEq n] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]




theorem sourceForcingIntegral_converges_of_exponential_envelope
    {B : (n × n × Bool) → ℝ≥0 → Ω → ℝ} (hB : ∀ a, IsBrownianReal (B a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω-B a s ω) inferInstance) (ℱ s) P)
    (M : ℝ≥0 → Ω → Matrix n n ℂ) (μ : ℝ) (hMa : StronglyAdapted ℱ M)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (c : ℝ) (hc : 0 < c)
    (henv : ∀ᵐ ω ∂P, ∃ C : ℝ, 0 ≤ C ∧ ∀ t,
      ‖M t ω‖ ≤ C*Real.exp (-c*(t : ℝ))) :
    ∃ Z : Ω → Matrix n n ℂ, Measurable Z ∧ (∀ ω, (Z ω).IsHermitian) ∧
      ∀ᵐ ω ∂P, Tendsto
        (fun t => sourceForcingIntegral hB ℱ hBa hind M μ hMa hMc t ω) atTop (nhds (Z ω)) := by
  let σ := fun a t ω => forcingDiffusion (M t ω) a
  have hσa a : StronglyAdapted ℱ (σ a) :=
    fun t => (continuous_forcingDiffusion a).comp_stronglyMeasurable (hMa t)
  have hσc a : ∀ᵐ ω ∂P, Continuous (fun t => σ a t ω) :=
    hMc.mono fun _ h => (continuous_forcingDiffusion a).comp h
  have hDiff := ae_forcingDiffusion_entries_exponential_envelope P M c henv
  have hσenv a r i j : ∀ᵐ ω ∂P, ∃ C : ℝ, 0 ≤ C ∧ ∀ t,
      ‖matrixEntryCoordinate (σ a) r i j t ω‖ ≤ C*Real.exp (-(2*c)*(t : ℝ)) := by
    filter_upwards [hDiff] with ω h
    obtain ⟨D, hD, hd⟩ := h
    refine ⟨D, hD, ?_⟩
    intro t
    cases r <;> exact hd a _ i j t
  obtain ⟨N, hNm, hNlim⟩ := matrixItoSum_converges_of_exponential_envelopes
    hB ℱ hBa hind σ hσa hσc (2*c) (by positivity) hσenv
  let A := fun t ω => forcingDrift μ (M t ω)
  have hAa : StronglyAdapted ℱ A :=
    fun t => (continuous_forcingDrift μ).comp_stronglyMeasurable (hMa t)
  have hAc : ∀ᵐ ω ∂P, Continuous (fun t => A t ω) :=
    hMc.mono fun _ h => (continuous_forcingDrift μ).comp h
  have hAI : ∀ᵐ ω ∂P, IntegrableOn (fun u : ℝ => A u.toNNReal ω) (Ici 0) volume := by
    filter_upwards [hMc, henv] with ω hmc h
    obtain ⟨C, _hC, hC⟩ := h
    exact forcingDrift_integrableOn_of_global_envelope (fun t => M t ω) hmc C c μ hc hC
  obtain ⟨D, hDm, hDlim⟩ := matrixTimeIntegral_converges ℱ A hAa hAc hAI
  let V := fun ω => N ω+D ω
  have hVm : Measurable V := hNm.fun_add hDm
  let F := sourceForcingIntegral hB ℱ hBa hind M μ hMa hMc
  have hVlim : ∀ᵐ ω ∂P, Tendsto (fun t => F t ω) atTop (nhds (V ω)) := by
    filter_upwards [hNlim, hDlim, sourceForcingIntegral_decomposition hB ℱ hBa hind M μ hMa hMc]
      with ω hn hd hf
    exact (hn.add hd).congr' (Eventually.of_forall fun t => (hf t).symm)
  have hVH : ∀ᵐ ω ∂P, (V ω).IsHermitian := by
    filter_upwards [hVlim, (sourceForcingIntegral_spec hB ℱ hBa hind M μ hMa hMc).2]
      with ω hl hh
    have ha := JointSourceMatrices.continuous_adjoint.continuousAt.tendsto.comp hl
    have he : (fun t => (F t ω)ᴴ) =ᶠ[atTop] fun t => F t ω :=
      Eventually.of_forall fun t => (hh.2.2 t).eq
    exact tendsto_nhds_unique (ha.congr' he) hl
  let Z := fun ω => hermitianProjection (V ω)
  refine ⟨Z, (projectionLinear (n := n)).continuous.measurable.comp hVm,
    fun ω => hermitianProjection_isHermitian _, ?_⟩
  filter_upwards [hVlim, hVH] with ω hl hh
  simpa only [Z, hermitianProjection_eq _ hh] using hl

variable [Nonempty n]

/-- Reusable actual-source result for any fixed native negative-drift M.
The exponential envelope and invertibility are derived from its source SDE;
there is no supplied decay, row-energy, bracket, or moment hypothesis. -/
theorem native_source_forcing_integral_converges
    (B : (Bool × (n × n × Bool)) → ℝ≥0 → Ω → ℝ)
    (hB : ∀ a, IsBrownianReal (B a) P) (mB : ∀ a t, Measurable (B a t))
    (hpath : iIndepFun (fun a ω t => B a t ω) P)
    (ν μ : ℝ) (M : ℝ≥0 → Ω → Matrix n n ℂ)
    (hMW : StronglyAdapted (naturalFiltration (fun a t => mB (true,a) t)) M)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (hM0 : M 0 =ᵐ[P] fun _ => 1)
    (hMI : ∀ r i j T, (fun ω => matrixEntryCoordinate M r i j T ω -
      matrixEntryCoordinate M r i j 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate (fun t ω => (-ν) • M t ω) r i j u.toNNReal ω) =ᵐ[P]
      matrixIntegralValue (fun a => B (true,a)) (fun a => hB (true,a))
        (naturalFiltration (fun a t => mB (true,a) t))
        (stronglyAdapted_coordinate (fun a t => mB (true,a) t))
        (native_increment_indep (fun a => B (true,a)) (fun a => hB (true,a))
          (fun a t => mB (true,a) t) (hpath.precomp
            (show Function.Injective (fun a : n × n × Bool => (true,a)) from
              fun _ _ h => congrArg Prod.snd h)))
        forwardDiffusion continuous_forwardDiffusion M hMW hMc r i j T)
    (hν : ((Fintype.card n : ℝ)-1)/2 < ν) :
    let ℱ := naturalFiltration mB
    let hBa := stronglyAdapted_coordinate mB
    let hind := VariationSDEConstruction.driver_increment_indep_past B hB mB hpath
    let hMa := stronglyAdapted_transfer (fun a t => mB (true,a) t) ℱ (W_adapted mB) M hMW
    ∃ Z : Ω → Matrix n n ℂ, Measurable Z ∧ (∀ ω, (Z ω).IsHermitian) ∧
      ∀ᵐ ω ∂P, Tendsto
        (fun t => sourceForcingIntegral (fun a => hB (false,a)) ℱ (fun a => hBa (false,a))
          (fun a => hind (false,a)) M μ hMa hMc t ω) atTop (nhds (Z ω)) := by
  dsimp only
  let W := fun a => B (true,a)
  let hW := fun a => hB (true,a)
  let mW := fun a t => mB (true,a) t
  have hWi : iIndepFun (fun a ω t => W a t ω) P :=
    hpath.precomp (g := fun a : n × n × Bool => (true,a)) (fun _ _ h => congrArg Prod.snd h)
  let c := (2*ν-(Fintype.card n : ℝ)+1)/4
  have hc : 0 < c := by dsimp only [c]; linarith
  have henv := natural_multiplicative_global_exponential_envelope
    W hW mW hWi ν M hMW hMc hM0 hMI hν
  exact sourceForcingIntegral_converges_of_exponential_envelope
    (fun a => hB (false,a)) (naturalFiltration mB) (fun a => stronglyAdapted_coordinate mB (false,a))
    (fun a => VariationSDEConstruction.driver_increment_indep_past B hB mB hpath (false,a))
    M μ (stronglyAdapted_transfer mW (naturalFiltration mB) (W_adapted mB) M hMW) hMc c hc henv

/-- Source-only existence and almost-sure convergence of the improper
integral in (7), throughout Re(s)>-1/2. Its Hua–Pickrell law remains separate. -/
theorem exists_infinite_forcing_limit
    (B : (Bool × (n × n × Bool)) → ℝ≥0 → Ω → ℝ)
    (hB : ∀ a, IsBrownianReal (B a) P) (mB : ∀ a t, Measurable (B a t))
    (hpath : iIndepFun (fun a ω t => B a t ω) P) (s : ℂ) (hs : -(1/2 : ℝ) < s.re) :
    let ν := s.re + (Fintype.card n : ℝ)/2
    let μ := Real.sqrt 2*s.im
    let ℱ := naturalFiltration mB
    let hBa := stronglyAdapted_coordinate mB
    let hind := VariationSDEConstruction.driver_increment_indep_past B hB mB hpath
    ∃ M : ℝ≥0 → Ω → Matrix n n ℂ,
    ∃ hMW : StronglyAdapted (naturalFiltration (fun a t => mB (true,a) t)) M,
    ∃ hMa : StronglyAdapted ℱ M,
    ∃ hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω),
      (M 0 =ᵐ[P] fun _ => 1) ∧
      (∀ r i j T, (fun ω => matrixEntryCoordinate M r i j T ω -
        matrixEntryCoordinate M r i j 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
          matrixEntryCoordinate (fun t ω => (-ν) • M t ω) r i j u.toNNReal ω) =ᵐ[P]
        matrixIntegralValue (fun a => B (true,a)) (fun a => hB (true,a))
          (naturalFiltration (fun a t => mB (true,a) t))
          (stronglyAdapted_coordinate (fun a t => mB (true,a) t))
          (native_increment_indep (fun a => B (true,a)) (fun a => hB (true,a))
            (fun a t => mB (true,a) t) (hpath.precomp
              (show Function.Injective (fun a : n × n × Bool => (true,a)) from
                fun _ _ h => congrArg Prod.snd h)))
          forwardDiffusion continuous_forwardDiffusion M hMW hMc r i j T) ∧
      ∃ Z : Ω → Matrix n n ℂ, Measurable Z ∧ (∀ ω, (Z ω).IsHermitian) ∧
        ∀ᵐ ω ∂P, Tendsto
          (fun t => sourceForcingIntegral (fun a => hB (false,a)) ℱ (fun a => hBa (false,a))
            (fun a => hind (false,a)) M μ hMa hMc t ω) atTop (nhds (Z ω)) := by
  dsimp only
  let ν := s.re+(Fintype.card n : ℝ)/2
  let μ := Real.sqrt 2*s.im
  have hν : ((Fintype.card n : ℝ)-1)/2 < ν := by dsimp only [ν]; linarith
  let W := fun a => B (true,a)
  let hW := fun a => hB (true,a)
  let mW := fun a t => mB (true,a) t
  have hWi : iIndepFun (fun a ω t => W a t ω) P :=
    hpath.precomp (g := fun a : n × n × Bool => (true,a)) (fun _ _ h => congrArg Prod.snd h)
  obtain ⟨M, _K, hMW, _hKW, hMc, _hKc, hinit, _hinv, hMI, _hKI, _hKadjI⟩ :=
    exists_W_natural_source_matrices W hW mW hWi (-ν)
  have hM0 := hinit.mono fun _ h => h.1
  have hMa := stronglyAdapted_transfer mW (naturalFiltration mB) (W_adapted mB) M hMW
  exact ⟨M, hMW, hMa, hMc, hM0, hMI,
    native_source_forcing_integral_converges B hB mB hpath ν μ M hMW hMc hM0 hMI hν⟩

end MatrixBougerol.MatrixForcingInfiniteLimit
