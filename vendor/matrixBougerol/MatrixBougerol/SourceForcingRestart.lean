module

public import MatrixBougerol.SourceForcingTimeShift
public import MatrixBougerol.SourceForcingInitialConjugation
public import MatrixBougerol.MultiplicativeRestartVersion
public import MatrixBougerol.MultiplicativeRestartSource
public import MatrixBougerol.NaturalFiltrationItoTransfer

/-! Actual forcing restart calculus and a future-natural multiplicative
restart producer. No restart, integral equality, independence or law target
is assumed. Conditional helpers consume only literal process relations. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal
open MatrixBougerol.HermitianForcingIntegral MatrixBougerol.MatrixItoProduct
open MatrixBougerol.MatrixInitialCoefficientIto MatrixBougerol.VariationIto
open MatrixBougerol.MatrixInitialCoefficientItoSum MatrixBougerol.MatrixInitialCoefficientItoSDE
open MatrixBougerol.SourceForcingReversal MatrixBougerol.SourceForcingInitialConjugation
open MatrixBougerol.CanonicalItoTimeShift MatrixBougerol.MultiplicativeRestartShift
open MatrixBougerol.SourceForcingTimeShift MatrixBougerol.MultiplicativeRestartVersion
open MatrixBougerol.MultiplicativeRestartNatural
open MatrixBougerol.FiniteBrownianFiltration MatrixBougerol.NaturalFiltrationItoTransfer
open MatrixBougerol.JointSourceMatrices

namespace MatrixBougerol.SourceForcingRestart

variable {Ω n : Type*} [Fintype n] [DecidableEq n] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]

omit [Fintype n] [DecidableEq n] [IsProbabilityMeasure P] in
lemma matrixTimeIntegral_path_congr (A D : ℝ≥0 → Ω → Matrix n n ℂ)
    (ω : Ω) (hAD : ∀ t, A t ω=D t ω) (T : ℝ≥0) :
    matrixTimeIntegral A T ω=matrixTimeIntegral D T ω := by
  have he (r : Bool) (i j : n) :
      (∫ u in Ioc (0:ℝ) (T:ℝ), matrixEntryCoordinate A r i j u.toNNReal ω) =
      ∫ u in Ioc (0:ℝ) (T:ℝ), matrixEntryCoordinate D r i j u.toNNReal ω :=
    integral_congr_ae (Eventually.of_forall fun u =>
      congrArg (fun Z : Matrix n n ℂ => if r then (Z i j).im else (Z i j).re) (hAD u.toNNReal))
  apply Matrix.ext
  intro i j
  exact Complex.ext (he false i j) (he true i j)

/-- Actual forcing integrals agree on one event for all times when their
continuous adapted matrix integrands agree on one event for all times. -/
theorem sourceForcingIntegral_indistinguishable
    {B : (n × n × Bool) → ℝ≥0 → Ω → ℝ}
    (hB : ∀ a, IsBrownianReal (B a) P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a u v, u ≤ v → Indep
      (MeasurableSpace.comap (fun ω => B a v ω-B a u ω) inferInstance) (ℱ u) P)
    (M N : ℝ≥0 → Ω → Matrix n n ℂ) (μ : ℝ)
    (hMa : StronglyAdapted ℱ M) (hNa : StronglyAdapted ℱ N)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hNc : ∀ᵐ ω ∂P, Continuous (fun t => N t ω))
    (hMN : ∀ᵐ ω ∂P, ∀ t, M t ω=N t ω) :
    ∀ᵐ ω ∂P, ∀ T, sourceForcingIntegral hB ℱ hBa hind M μ hMa hMc T ω =
      sourceForcingIntegral hB ℱ hBa hind N μ hNa hNc T ω := by
  have hi := matrixItoSum_indistinguishable hB ℱ hBa hind
    (fun a t ω => forcingDiffusion (M t ω) a) (fun a t ω => forcingDiffusion (N t ω) a)
    (fun a t => (continuous_forcingDiffusion a).comp_stronglyMeasurable (hMa t))
    (fun a t => (continuous_forcingDiffusion a).comp_stronglyMeasurable (hNa t))
    (fun a => hMc.mono fun _ h => (continuous_forcingDiffusion a).comp h)
    (fun a => hNc.mono fun _ h => (continuous_forcingDiffusion a).comp h)
    (hMN.mono fun _ h t a => congrArg (fun A => forcingDiffusion A a) (h t))
  filter_upwards [hi,hMN,sourceForcingIntegral_decomposition hB ℱ hBa hind M μ hMa hMc,
    sourceForcingIntegral_decomposition hB ℱ hBa hind N μ hNa hNc] with ω hi hm hf hg
  intro T
  rw [hf T,hg T,hi T]
  congr 1
  exact matrixTimeIntegral_path_congr _ _ ω
    (fun t => congrArg (forcingDrift μ) (hm t)) T

/-- A literal matrix restart relation yields the actual forcing increment
identity. The future driver is the shifted original Brownian matrix. -/
theorem sourceForcingIntegral_restart_of_relation
    {B : (n × n × Bool) → ℝ≥0 → Ω → ℝ}
    (hB : ∀ a, IsBrownianReal (B a) P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a u v, u ≤ v → Indep
      (MeasurableSpace.comap (fun ω => B a v ω-B a u ω) inferInstance) (ℱ u) P)
    (M Q : ℝ≥0 → Ω → Matrix n n ℂ) (μ : ℝ)
    (hMa : StronglyAdapted ℱ M) (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (s : ℝ≥0) (hQa : StronglyAdapted (shiftedFiltration ℱ s) Q)
    (hQc : ∀ᵐ ω ∂P, Continuous (fun t => Q t ω))
    (hrel : ∀ᵐ ω ∂P, ∀ t, M (s+t) ω=M s ω*Q t ω) :
    ∀ᵐ ω ∂P, ∀ t,
      sourceForcingIntegral hB ℱ hBa hind M μ hMa hMc (s+t) ω =
        sourceForcingIntegral hB ℱ hBa hind M μ hMa hMc s ω +
        M s ω*sourceForcingIntegral (fun a => shiftedBrownian_isBrownian (hB a) s)
          (shiftedFiltration ℱ s) (fun a => shiftedBrownian_adapted ℱ (B a) (hBa a) s)
          (fun a => shiftedBrownian_increment_indep ℱ (B a) (hind a) s)
          Q μ hQa hQc t ω*(M s ω)ᴴ := by
  let ℱs := shiftedFiltration ℱ s
  have hMs : StronglyMeasurable[ℱs 0] (M s) := by
    change StronglyMeasurable[ℱ (s+0)] (M s)
    rw [add_zero]
    exact hMa s
  have he := sourceForcingIntegral_indistinguishable
    (fun a => shiftedBrownian_isBrownian (hB a) s) ℱs
    (fun a => shiftedBrownian_adapted ℱ (B a) (hBa a) s)
    (fun a => shiftedBrownian_increment_indep ℱ (B a) (hind a) s)
    (shiftMatrix M s) (fun t ω => M s ω*Q t ω) μ (shiftMatrix_adapted ℱ M hMa s)
    (left_adapted ℱs (M s) hMs Q hQa) (shiftMatrix_continuous M hMc s)
    (left_continuous (M s) Q hQc) hrel
  have hp := sourceForcingIntegral_initial_conjugation
    (fun a => shiftedBrownian_isBrownian (hB a) s) ℱs
    (fun a => shiftedBrownian_adapted ℱ (B a) (hBa a) s)
    (fun a => shiftedBrownian_increment_indep ℱ (B a) (hind a) s)
    (M s) hMs Q μ hQa hQc
  have ht := sourceForcingIntegral_timeShift hB ℱ hBa hind M μ hMa hMc s
  filter_upwards [ht,he,hp] with ω ht he hp
  intro t
  exact sub_eq_iff_eq_add'.mp ((ht t).trans ((he t).trans (hp t)))

/-- Closed source construction of a multiplicative process, its inverse,
a future-increment-natural restart and the actual forcing increment identity.
Only the original Brownian source model, real parameters and restart time
are inputs; no inverse, restart, moment or forcing identity is supplied. -/
theorem exists_source_forcing_restart
    (B : (Bool × (n × n × Bool)) → ℝ≥0 → Ω → ℝ)
    (hB : ∀ a, IsBrownianReal (B a) P) (mB : ∀ a t, Measurable (B a t))
    (hpath : iIndepFun (fun a ω t => B a t ω) P) (ν μ : ℝ) (s : ℝ≥0) :
    let ℱ := naturalFiltration mB
    let W := fun a => B (true,a)
    let hW := fun a => hB (true,a)
    let mW := fun a t => mB (true,a) t
    let hWpath := hpath.precomp (show Function.Injective (fun a : n × n × Bool => (true,a)) from
      fun _ _ h => (Prod.mk.inj h).2)
    let Ws := fun a => shiftedBrownian (W a) s
    let hWs := fun a => shiftedBrownian_isBrownian (hW a) s
    let mWs := shifted_driver_measurable W mW s
    let hpathWs := shifted_driver_path_indep W hWpath s
    let ℱWs := naturalFiltration mWs
    ∃ M K : ℝ≥0 → Ω → Matrix n n ℂ,
    ∃ hMa : StronglyAdapted ℱ M,
    ∃ _hKa : StronglyAdapted ℱ K,
    ∃ hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω),
    ∃ _hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω),
      (∀ᵐ ω ∂P, M 0 ω=1 ∧ K 0 ω=1) ∧
      (∀ᵐ ω ∂P, ∀ t, IsUnit (M t ω) ∧ M t ω*K t ω=1 ∧ K t ω*M t ω=1 ∧
        K t ω=(M t ω)⁻¹ ∧ (K t ω)ᴴ=((M t ω)ᴴ)⁻¹) ∧
      (∀ r i j T, (fun ω => matrixEntryCoordinate M r i j T ω -
        matrixEntryCoordinate M r i j 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
          matrixEntryCoordinate (fun t ω => ν • M t ω) r i j u.toNNReal ω) =ᵐ[P]
        matrixIntegralValue W hW ℱ (W_adapted mB) (W_increment_indep_past hB mB hpath)
          forwardDiffusion continuous_forwardDiffusion M hMa hMc r i j T) ∧
      ∃ N : ℝ≥0 → Ω → Matrix n n ℂ,
      ∃ hNa : StronglyAdapted ℱWs N,
      ∃ hNc : ∀ᵐ ω ∂P, Continuous (fun t => N t ω),
      let hNaShift := stronglyAdapted_transfer mWs (shiftedFiltration ℱ s)
        (fun a => shiftedBrownian_adapted ℱ (W a) (W_adapted mB a) s) N hNa;
        (N 0 =ᵐ[P] fun _ => 1) ∧
        (∀ r i j T, (fun ω => matrixEntryCoordinate N r i j T ω -
          matrixEntryCoordinate N r i j 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
            matrixEntryCoordinate (fun t ω => ν • N t ω) r i j u.toNNReal ω) =ᵐ[P]
          matrixIntegralValue Ws hWs ℱWs (stronglyAdapted_coordinate mWs)
            (forward_natural_increment_indep_past Ws hWs mWs hpathWs)
            forwardDiffusion continuous_forwardDiffusion N hNa hNc r i j T) ∧
        (∀ᵐ ω ∂P, ∀ t, N t ω=(M s ω)⁻¹*M (s+t) ω) ∧
        (∀ᵐ ω ∂P, ∀ t,
          sourceForcingIntegral (fun a => hB (false,a)) ℱ
            (fun a => stronglyAdapted_coordinate mB (false,a))
            (fun a u v huv => coordinate_increment_indep_past (s:=u) (t:=v)
              (fun a => (hB a).toIsPreBrownianReal) mB hpath (false,a) huv)
            M μ hMa hMc (s+t) ω =
          sourceForcingIntegral (fun a => hB (false,a)) ℱ
            (fun a => stronglyAdapted_coordinate mB (false,a))
            (fun a u v huv => coordinate_increment_indep_past (s:=u) (t:=v)
              (fun a => (hB a).toIsPreBrownianReal) mB hpath (false,a) huv)
            M μ hMa hMc s ω +
          M s ω*sourceForcingIntegral (fun a => shiftedBrownian_isBrownian (hB (false,a)) s)
            (shiftedFiltration ℱ s)
            (fun a => shiftedBrownian_adapted ℱ (B (false,a)) (stronglyAdapted_coordinate mB (false,a)) s)
            (fun a => shiftedBrownian_increment_indep ℱ (B (false,a))
              (fun u v huv => coordinate_increment_indep_past (s:=u) (t:=v)
                (fun a => (hB a).toIsPreBrownianReal) mB hpath (false,a) huv) s)
            N μ hNaShift hNc t ω*(M s ω)ᴴ) := by
  dsimp only
  let ℱ := naturalFiltration mB
  let W := fun a => B (true,a)
  let hW := fun a => hB (true,a)
  let mW := fun a t => mB (true,a) t
  let mWs := shifted_driver_measurable W mW s
  obtain ⟨M,K,hMa,hKa,hMc,hKc,hinit,hinv,hMI,N,hNa,hNc,hN0,hNI,hN⟩ :=
    MultiplicativeRestartSource.exists_source_restart_natural_version B hB mB hpath ν s
  let hNaShift := stronglyAdapted_transfer mWs (shiftedFiltration ℱ s)
    (fun a => shiftedBrownian_adapted ℱ (W a) (W_adapted mB a) s) N hNa
  have hrel : ∀ᵐ ω ∂P, ∀ t, M (s+t) ω=M s ω*N t ω := by
    filter_upwards [hN,hinv] with ω hn hi
    intro t
    have hn' : N t ω=K s ω*M (s+t) ω := by
      rw [hn t, (hi s).2.2.2.1]
    have he := congrArg (fun A => M s ω*A) hn'
    simpa only [← Matrix.mul_assoc, (hi s).2.1, Matrix.one_mul] using he.symm
  have hF := sourceForcingIntegral_restart_of_relation (fun a => hB (false,a)) ℱ
    (fun a => stronglyAdapted_coordinate mB (false,a))
    (fun a u v huv => coordinate_increment_indep_past (s:=u) (t:=v)
      (fun a => (hB a).toIsPreBrownianReal) mB hpath (false,a) huv)
    M N μ hMa hMc s hNaShift hNc hrel
  exact ⟨M,K,hMa,hKa,hMc,hKc,hinit,hinv,hMI,N,hNa,hNc,hN0,hNI,hN,hF⟩

end MatrixBougerol.SourceForcingRestart
