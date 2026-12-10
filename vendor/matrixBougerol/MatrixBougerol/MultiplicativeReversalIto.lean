module

public import MatrixBougerol.MultiplicativeReversalItoAlgebra






@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory Matrix.Norms.L2Operator
open LaguerreGeneral.Internal
open MatrixBougerol.MatrixInitialCoefficientIto MatrixBougerol.MatrixInitialCoefficientItoSum
open MatrixBougerol.MultiplicativeReversalMesh MatrixBougerol.MultiplicativeReversalItoLimits
open MatrixBougerol.CanonicalItoTimeShift MatrixBougerol.MultiplicativeRestartShift
open MatrixBougerol.ExtendedBrownianReversal

namespace MatrixBougerol.MultiplicativeReversalIto

variable {Ω d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Literal actual finite-family canonical matrix integral against right
matrix directions. This is a value definition, not an SDE assumption bundle. -/
noncomputable def rightIntegral
    {B : ι → ℝ≥0 → Ω → ℝ} (hB : ∀ a, IsBrownianReal (B a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω-B a s ω) inferInstance) (ℱ s) P)
    (D : ι → Matrix d d ℂ) (M : ℝ≥0 → Ω → Matrix d d ℂ)
    (hMa : StronglyAdapted ℱ M) (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) :
    ℝ≥0 → Ω → Matrix d d ℂ :=
  matrixItoSum hB ℱ hBa hind (rightCoefficient D M)
    (rightCoefficient_adapted ℱ D M hMa) (rightCoefficient_continuous D M hMc)

omit [DecidableEq d] in
/-- The actual finite canonical integral has continuous sample paths. -/
lemma rightIntegral_continuous
    {B : ι → ℝ≥0 → Ω → ℝ} (hB : ∀ a, IsBrownianReal (B a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω-B a s ω) inferInstance) (ℱ s) P)
    (D : ι → Matrix d d ℂ) (M : ℝ≥0 → Ω → Matrix d d ℂ)
    (hMa : StronglyAdapted ℱ M) (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) :
    ∀ᵐ ω ∂P, Continuous (fun t => rightIntegral hB ℱ hBa hind D M hMa hMc t ω) := by
  have hc a r i j := (continuousLocalIto_spec (hB a) ℱ (hBa a) (hind a)
    (MatrixItoProduct.matrixEntryCoordinate (rightCoefficient D M a) r i j)
    (MatrixProcessItoProduct.matrixEntryCoordinate_adapted ℱ _
      (rightCoefficient_adapted ℱ D M hMa a) r i j)
    (MatrixProcessItoProduct.matrixEntryCoordinate_continuous _
      (rightCoefficient_continuous D M hMc a) r i j)).2.1
  filter_upwards [ae_all_iff.mpr fun a => ae_all_iff.mpr fun r =>
    ae_all_iff.mpr fun i => ae_all_iff.mpr (hc a r i)] with ω hc
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have hr := continuous_finsetSum Finset.univ (fun a _ => hc a false i j)
  have hi := continuous_finsetSum Finset.univ (fun a _ => hc a true i j)
  convert (Complex.continuous_ofReal.comp hr).add
    ((Complex.continuous_ofReal.comp hi).mul (continuous_const : Continuous (fun _ : ℝ≥0 => Complex.I))) using 1
  funext t
  apply Complex.ext <;> simp [rightIntegral, matrixItoSum, MatrixItoProduct.asComplexMatrix,
    VariationIto.coordinateItoSum]

/-- An exact prefix matrix process; outside the horizon it is still defined
by NNReal truncated subtraction, without a stochastic interpretation there. -/
def reverseProcess (C : Ω → Matrix d d ℂ) (M : ℝ≥0 → Ω → Matrix d d ℂ) (T : ℝ≥0) :
    ℝ≥0 → Ω → Matrix d d ℂ := fun t ω => reverseMatrix (C ω) (fun v => M v ω) T t

omit [DecidableEq d] [Fintype ι] [IsProbabilityMeasure P] in
lemma reverseProcess_continuous (C : Ω → Matrix d d ℂ) (M : ℝ≥0 → Ω → Matrix d d ℂ)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, Continuous (fun t => reverseProcess C M T t ω) :=
  hMc.mono fun _ hc => continuous_const.mul (hc.comp (continuous_const.sub continuous_id))




theorem rightIntegral_reversal_fixed
    {B : ι → ℝ≥0 → Ω → ℝ} (hB : ∀ a, IsBrownianReal (B a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω-B a s ω) inferInstance) (ℱ s) P)
    (D : ι → Matrix d d ℂ) (M : ℝ≥0 → Ω → Matrix d d ℂ)
    (hMa : StronglyAdapted ℱ M) (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (C : Ω → Matrix d d ℂ) (T : ℝ≥0)
    (𝒢 : Filtration ℝ≥0 mΩ)
    (hRa : ∀ a, StronglyAdapted 𝒢 (extendedReversal (B a) T))
    (hindR : ∀ a s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => extendedReversal (B a) T t ω-extendedReversal (B a) T s ω) inferInstance) (𝒢 s) P)
    (hNa : StronglyAdapted 𝒢 (reverseProcess C M T)) (u : ℝ≥0) (hu : u ≤ T)
    (hQ : TendstoInMeasure P (fun n ω => mixedSum (fun t => M t ω)
      (fun t => driverMatrix D B t ω) (T-u) u n) atTop (fun _ => 0)) :
    (fun ω => C ω*(rightIntegral hB ℱ hBa hind D M hMa hMc T ω -
      rightIntegral hB ℱ hBa hind D M hMa hMc (T-u) ω)) =ᵐ[P]
      fun ω => -rightIntegral (fun a => extendedReversal_isBrownianReal (hB a) T)
        𝒢 hRa hindR D (reverseProcess C M T) hNa (reverseProcess_continuous C M hMc T) u ω := by
  let s := T-u
  let Ms := shiftMatrix M s
  have hMsa := shiftMatrix_adapted ℱ M hMa s
  have hMsc := shiftMatrix_continuous M hMc s
  let I := rightIntegral (fun a => shiftedBrownian_isBrownian (hB a) s)
    (shiftedFiltration ℱ s) (fun a => shiftedBrownian_adapted ℱ (B a) (hBa a) s)
    (fun a => shiftedBrownian_increment_indep ℱ (B a) (hind a) s) D Ms hMsa hMsc
  let N := reverseProcess C M T
  have hNc := reverseProcess_continuous C M hMc T
  let J := rightIntegral (fun a => extendedReversal_isBrownianReal (hB a) T)
    𝒢 hRa hindR D N hNa hNc
  have hF : TendstoInMeasure P (fun n ω => leftSum (fun t => M t ω)
      (fun t => driverMatrix D B t ω) s u n) atTop (I u) := by
    have h := matrixItoLeftSum_tendstoInMeasure (fun a => shiftedBrownian (B a) s)
      (fun a => shiftedBrownian_isBrownian (hB a) s) (shiftedFiltration ℱ s)
      (fun a => shiftedBrownian_adapted ℱ (B a) (hBa a) s)
      (fun a => shiftedBrownian_increment_indep ℱ (B a) (hind a) s)
      (rightCoefficient D Ms) (rightCoefficient_adapted _ D Ms hMsa)
      (rightCoefficient_continuous D Ms hMsc) u
    exact TendstoInMeasure.congr (fun n => Eventually.of_forall fun ω =>
      (leftSum_driverMatrix D B M s u n ω).symm) ae_eq_rfl h
  have hR : TendstoInMeasure P (fun n ω => leftSum (fun t => N t ω)
      (reverseDriver (fun t => driverMatrix D B t ω) T) 0 u n) atTop (J u) := by
    have h := matrixItoLeftSum_tendstoInMeasure (fun a => extendedReversal (B a) T)
      (fun a => extendedReversal_isBrownianReal (hB a) T) 𝒢 hRa hindR
      (rightCoefficient D N) (rightCoefficient_adapted _ D N hNa)
      (rightCoefficient_continuous D N hNc) u
    exact TendstoInMeasure.congr (fun n => Eventually.of_forall fun ω =>
      (leftSum_reverse_driverMatrix D B N T u hu n ω).symm) ae_eq_rfl h
  obtain ⟨φ,hφ,hFω⟩ := hF.exists_seq_tendsto_ae
  obtain ⟨ψ,hψ,hRω⟩ := (hR.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨χ,hχ,hQω⟩ := (hQ.comp (hφ.comp hψ).tendsto_atTop).exists_seq_tendsto_ae
  have hshift := matrixItoSum_timeShift hB ℱ hBa hind (rightCoefficient D M)
    (rightCoefficient_adapted ℱ D M hMa) (rightCoefficient_continuous D M hMc) s
  filter_upwards [hFω,hRω,hQω,hshift] with ω hf hr hq hs
  have hf' := (tendsto_const_nhds.mul ((hf.comp hψ.tendsto_atTop).comp hχ.tendsto_atTop) :
    Tendsto (fun k => C ω*leftSum (fun t => M t ω) (fun t => driverMatrix D B t ω) s u
      (φ (ψ (χ k)))) atTop (𝓝 (C ω*I u ω)))
  have hq' : Tendsto (fun k => C ω*mixedSum (fun t => M t ω)
      (fun t => driverMatrix D B t ω) (T-u) u (φ (ψ (χ k)))) atTop (𝓝 (C ω*0)) :=
    tendsto_const_nhds.mul hq
  have hr' := (hr.comp hχ.tendsto_atTop).neg.sub hq'
  have heq := tendsto_nhds_unique hf' (hr'.congr' (Eventually.of_forall fun k =>
    (leftSum_reflection_with_mixed (C ω) (fun t => M t ω) (fun t => driverMatrix D B t ω)
      T u hu (φ (ψ (χ k)))).symm))
  have htime : s+u = T := tsub_add_cancel_of_le hu
  have hsi := hs u
  change rightIntegral hB ℱ hBa hind D M hMa hMc (s+u) ω -
    rightIntegral hB ℱ hBa hind D M hMa hMc s ω = I u ω at hsi
  rw [htime] at hsi
  rw [hsi]
  simpa only [Matrix.mul_zero, sub_zero] using heq

/-- Conditional actual stochastic-integral reversal, on one event for every
elapsed time in the fixed prefix. The covariation limits remain visible
until the source SDE producer discharges them. -/
theorem rightIntegral_reversal
    {B : ι → ℝ≥0 → Ω → ℝ} (hB : ∀ a, IsBrownianReal (B a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω-B a s ω) inferInstance) (ℱ s) P)
    (D : ι → Matrix d d ℂ) (M : ℝ≥0 → Ω → Matrix d d ℂ)
    (hMa : StronglyAdapted ℱ M) (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (C : Ω → Matrix d d ℂ) (T : ℝ≥0)
    (𝒢 : Filtration ℝ≥0 mΩ)
    (hRa : ∀ a, StronglyAdapted 𝒢 (extendedReversal (B a) T))
    (hindR : ∀ a s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => extendedReversal (B a) T t ω-extendedReversal (B a) T s ω) inferInstance) (𝒢 s) P)
    (hNa : StronglyAdapted 𝒢 (reverseProcess C M T))
    (hQ : ∀ u ≤ T, TendstoInMeasure P (fun n ω => mixedSum (fun t => M t ω)
      (fun t => driverMatrix D B t ω) (T-u) u n) atTop (fun _ => 0)) :
    ∀ᵐ ω ∂P, ∀ u ≤ T,
      C ω*(rightIntegral hB ℱ hBa hind D M hMa hMc T ω -
        rightIntegral hB ℱ hBa hind D M hMa hMc (T-u) ω) =
      -rightIntegral (fun a => extendedReversal_isBrownianReal (hB a) T)
        𝒢 hRa hindR D (reverseProcess C M T) hNa (reverseProcess_continuous C M hMc T) u ω := by
  let I := rightIntegral hB ℱ hBa hind D M hMa hMc
  let J := rightIntegral (fun a => extendedReversal_isBrownianReal (hB a) T)
    𝒢 hRa hindR D (reverseProcess C M T) hNa (reverseProcess_continuous C M hMc T)
  have hIc := rightIntegral_continuous hB ℱ hBa hind D M hMa hMc
  have hJc := rightIntegral_continuous (fun a => extendedReversal_isBrownianReal (hB a) T)
    𝒢 hRa hindR D (reverseProcess C M T) hNa (reverseProcess_continuous C M hMc T)
  let X := fun t ω => C ω*(I T ω-I (T-min t T) ω)
  let Y := fun t ω => -J (min t T) ω
  have hx : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) := hIc.mono fun _ hc =>
    continuous_const.mul (continuous_const.sub (hc.comp
      (continuous_const.sub (continuous_id.min continuous_const))))
  have hy : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω) := hJc.mono fun _ hc =>
    (hc.comp (continuous_id.min continuous_const)).neg
  have he (t : ℝ≥0) : X t =ᵐ[P] Y t :=
    rightIntegral_reversal_fixed hB ℱ hBa hind D M hMa hMc C T 𝒢 hRa hindR hNa
      (min t T) (min_le_right _ _) (hQ _ (min_le_right _ _))
  let q := TopologicalSpace.denseSeq ℝ≥0
  have hq : DenseRange q := TopologicalSpace.denseRange_denseSeq ℝ≥0
  filter_upwards [hx,hy,ae_all_iff.mpr fun k => he (q k)] with ω hxc hyc heq
  have hf := hq.equalizer hxc hyc (funext heq)
  intro u hu
  simpa only [X,Y,min_eq_left hu] using congrFun hf u

end MatrixBougerol.MultiplicativeReversalIto
