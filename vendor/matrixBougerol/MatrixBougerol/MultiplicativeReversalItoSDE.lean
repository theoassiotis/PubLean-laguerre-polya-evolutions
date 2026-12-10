module

public import MatrixBougerol.MultiplicativeReversalItoDrift

/-! The actual forward matrix SDE and the proved stochastic-integral
reflection imply the actual reverse SDE. Reverse adaptation and the
vanishing mixed mesh limit are explicit conditional source hypotheses. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory Matrix.Norms.L2Operator
open LaguerreGeneral.Internal
open MatrixBougerol.MatrixInitialCoefficientIto MatrixBougerol.MatrixInitialCoefficientItoSDE
open MatrixBougerol.MultiplicativeReversalMesh MatrixBougerol.ExtendedBrownianReversal

namespace MatrixBougerol.MultiplicativeReversalIto

variable {Ω d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Genuine conditional matrix SDE reversal. For the paper take
`D a = (1 / sqrt 2) • NoiseAlgebra.direction a` and `C = K T`.
The noise sign is positive and the drift parameter changes from `ν` to `-ν`.
No reverse SDE, reverse integral, moment bound, or state bound is assumed. -/
theorem multiplicative_reverse_sde
    {B : ι → ℝ≥0 → Ω → ℝ} (hB : ∀ a, IsBrownianReal (B a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω-B a s ω) inferInstance) (ℱ s) P)
    (D : ι → Matrix d d ℂ) (ν : ℝ) (M : ℝ≥0 → Ω → Matrix d d ℂ)
    (hMa : StronglyAdapted ℱ M) (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hMI : ∀ t, (fun ω => M t ω-M 0 ω-matrixTimeIntegral (fun v ω => ν • M v ω) t ω) =ᵐ[P]
      rightIntegral hB ℱ hBa hind D M hMa hMc t)
    (C : Ω → Matrix d d ℂ) (T : ℝ≥0)
    (𝒢 : Filtration ℝ≥0 mΩ)
    (hRa : ∀ a, StronglyAdapted 𝒢 (extendedReversal (B a) T))
    (hindR : ∀ a s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => extendedReversal (B a) T t ω-extendedReversal (B a) T s ω) inferInstance) (𝒢 s) P)
    (hNa : StronglyAdapted 𝒢 (reverseProcess C M T))
    (hQ : ∀ u ≤ T, TendstoInMeasure P (fun n ω => mixedSum (fun t => M t ω)
      (fun t => driverMatrix D B t ω) (T-u) u n) atTop (fun _ => 0)) :
    ∀ᵐ ω ∂P, ∀ u ≤ T,
      reverseProcess C M T u ω-reverseProcess C M T 0 ω-
        matrixTimeIntegral (fun t ω => (-ν) • reverseProcess C M T t ω) u ω =
      rightIntegral (fun a => extendedReversal_isBrownianReal (hB a) T)
        𝒢 hRa hindR D (reverseProcess C M T) hNa (reverseProcess_continuous C M hMc T) u ω := by
  let A := matrixTimeIntegral (fun t ω => ν • M t ω)
  let I := rightIntegral hB ℱ hBa hind D M hMa hMc
  let N := reverseProcess C M T
  let J := rightIntegral (fun a => extendedReversal_isBrownianReal (hB a) T)
    𝒢 hRa hindR D N hNa (reverseProcess_continuous C M hMc T)
  let F := fun t ω => M t ω-M 0 ω-A t ω
  have hac : ∀ᵐ ω ∂P, Continuous (fun t => A t ω) :=
    matrixTimeIntegral_continuous _ (hMc.mono fun _ hc => hc.const_smul ν)
  have hIc := rightIntegral_continuous hB ℱ hBa hind D M hMa hMc
  have hFc : ∀ᵐ ω ∂P, Continuous (fun t => F t ω) := by
    filter_upwards [hMc,hac] with ω hm ha
    exact (hm.sub continuous_const).sub ha
  let q := TopologicalSpace.denseSeq ℝ≥0
  have hq : DenseRange q := TopologicalSpace.denseRange_denseSeq ℝ≥0
  have hMIall : ∀ᵐ ω ∂P, ∀ t, F t ω = I t ω := by
    filter_upwards [hFc,hIc,ae_all_iff.mpr fun k => hMI (q k)] with ω hf hi he
    have h := hq.equalizer hf hi (funext he)
    exact fun t => congrFun h t
  filter_upwards [hMIall,
    rightIntegral_reversal hB ℱ hBa hind D M hMa hMc C T 𝒢 hRa hindR hNa hQ,
    reverse_drift_increment ν C M hMc T] with ω hsource hreverse hdrift
  intro u hu
  have hs : M T ω-M (T-u) ω-(A T ω-A (T-u) ω) = I T ω-I (T-u) ω := by
    rw [← hsource T, ← hsource (T-u)]
    dsimp only [F]
    abel
  have he := congrArg (fun Z : Matrix d d ℂ => C ω*Z) hs
  rw [mul_sub, hdrift u hu, hreverse u hu] at he
  have hh : C ω*(M T ω-M (T-u) ω) +
      matrixTimeIntegral (fun t ω => (-ν) • N t ω) u ω = -J u ω := by
    simpa only [sub_neg_eq_add] using he
  change C ω*M (T-u) ω-C ω*M (T-0) ω-
    matrixTimeIntegral (fun t ω => (-ν) • N t ω) u ω = J u ω
  rw [tsub_zero]
  calc
    _ = -(C ω*(M T ω-M (T-u) ω)+
        matrixTimeIntegral (fun t ω => (-ν) • N t ω) u ω) := by rw [mul_sub]; abel
    _ = J u ω := by rw [hh,neg_neg]

end MatrixBougerol.MultiplicativeReversalIto
