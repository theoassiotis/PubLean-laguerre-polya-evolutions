module

public import MatrixBougerol.SourceForcingReversal
public import MatrixBougerol.NaturalFiltrationItoTransfer

/-! The reversed forcing is transferred from its literal initial
enlargements to any genuine common signed-reverse Brownian model. Raw and
natural multiplicative reversals are compared only on the actual prefix. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal
open MatrixBougerol.MatrixInitialCoefficientIto MatrixBougerol.MatrixItoProduct
open MatrixBougerol.MatrixInitialCoefficientItoSum MatrixBougerol.MatrixInitialCoefficientItoSDE
open MatrixBougerol.HermitianForcingIntegral MatrixBougerol.VariationProcess
open MatrixBougerol.SourceForcingReversalBasic MatrixBougerol.SourceForcingReversalModels
open MatrixBougerol.SourceForcingReversalNoise MatrixBougerol.SourceForcingReversal
open MatrixBougerol.FiniteBrownianFiltration MatrixBougerol.NaturalFiltrationItoTransfer
open MatrixBougerol.WholePathMeasurability MatrixBougerol.ReverseBrownianFiltration
open MatrixBougerol.MultiplicativeReverseAdaptation MatrixBougerol.ExtendedBrownianReversal
open MatrixBougerol.CanonicalItoDriverNeg

namespace MatrixBougerol.SourceForcingReversalTransfer

variable {Ω n : Type*} [Fintype n] [DecidableEq n] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {B W : (n × n × Bool) → ℝ≥0 → Ω → ℝ}

omit [DecidableEq n] in
theorem reverseW_adapted_initial (mB : ∀ a t, Measurable (B a t))
    (mW : ∀ a t, Measurable (W a t)) (T : ℝ≥0) (a b : n × n × Bool) :
    StronglyAdapted (reverseFiltration mB mW T a) (reverseDriver W T b) := by
  intro u
  have hv v : StronglyMeasurable[reverseFiltration mB mW T a u] (W b v) :=
    (stronglyMeasurable_wholePath mW (W b) (stronglyAdapted_coordinate mW b) v).mono le_sup_right
  by_cases hu : u ≤ T
  · have he : reverseDriver W T b u = (fun ω => W b (T-u) ω-W b T ω) :=
      funext fun ω => extendedReversal_of_le T hu ω
    rw [he]
    exact (hv (T-u)).sub (hv T)
  · have he : reverseDriver W T b u = (fun ω => W b u ω-2*W b T ω) :=
      funext fun ω => extendedReversal_of_gt T (lt_of_not_ge hu) ω
    rw [he]
    exact (hv u).sub ((hv T).const_mul 2)

omit [DecidableEq n] in
theorem reverse_natural_adapted_initial (mB : ∀ a t, Measurable (B a t))
    (mW : ∀ a t, Measurable (W a t)) (T : ℝ≥0) (Mhat : ℝ≥0 → Ω → Matrix n n ℂ)
    (hMhat : StronglyAdapted (reverseNaturalFiltration mW T) Mhat) (a : n × n × Bool) :
    StronglyAdapted (reverseFiltration mB mW T a) Mhat :=
  stronglyAdapted_transfer (reverseDriver_measurable mW T) (reverseFiltration mB mW T a)
    (fun b => reverseW_adapted_initial mB mW T a b) Mhat hMhat

omit [Fintype n] [DecidableEq n] [IsProbabilityMeasure P] in
theorem matrixTimeIntegral_prefix_congr (A D : ℝ≥0 → Ω → Matrix n n ℂ) (T : ℝ≥0)
    (hAD : ∀ᵐ ω ∂P, ∀ u, u ≤ T → A u ω=D u ω) :
    matrixTimeIntegral A T =ᵐ[P] matrixTimeIntegral D T := by
  filter_upwards [hAD] with ω h
  have he r i k : (∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate A r i k u.toNNReal ω) =
      ∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate D r i k u.toNNReal ω := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    exact congrArg (MatrixInitialCoefficientIto.entry r i k) (h u.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hu.2))
  apply Matrix.ext
  intro i k
  exact Complex.ext (he false i k) (he true i k)

section Model

variable (hB : ∀ a, IsBrownianReal (B a) P) (hW : IsGaussianProcess (driver W) P)
  (mB : ∀ a t, Measurable (B a t)) (mW : ∀ a t, Measurable (W a t))
  (hBW : ∀ a, IndepFun (fun ω t => B a t ω) (fun ω p => driver W p ω) P)
  (M K : ℝ≥0 → Ω → Matrix n n ℂ)
  (hMW : StronglyAdapted (naturalFiltration mW) M) (hKW : StronglyAdapted (naturalFiltration mW) K)
  (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (T : ℝ≥0)
  (𝒢 : Filtration ℝ≥0 mΩ)
  (hβa : ∀ a, StronglyAdapted 𝒢 (negDriver (extendedReversal (B a) T)))
  (hβi : ∀ a s t, s ≤ t → Indep (MeasurableSpace.comap
    (fun ω => negDriver (extendedReversal (B a) T) t ω-negDriver (extendedReversal (B a) T) s ω) inferInstance) (𝒢 s) P)
  (Mhat : ℝ≥0 → Ω → Matrix n n ℂ) (hMhatA : StronglyAdapted 𝒢 Mhat)
  (hMhatW : StronglyAdapted (reverseNaturalFiltration mW T) Mhat)
  (hMhatc : ∀ᵐ ω ∂P, Continuous (fun t => Mhat t ω))
  (hprefix : ∀ᵐ ω ∂P, ∀ u, u ≤ T → K T ω*M (T-u) ω=Mhat u ω)

include hMhatW hprefix in
theorem reversedNoise_eq_common :
    reversedNoise hB hW mB mW hBW M K hMW hKW hMc T T =ᵐ[P]
    matrixItoSum (fun a => negDriver_isBrownian (extendedReversal_isBrownianReal (hB a) T))
      𝒢 hβa hβi (fun a u ω => forcingDiffusion (Mhat u ω) a)
      (fun a u => (continuous_forcingDiffusion a).comp_stronglyMeasurable (hMhatA u))
      (fun a => hMhatc.mono fun _ hc => (continuous_forcingDiffusion a).comp hc) T := by
  let L := fun a u ω => forcingDiffusion (Mhat u ω) a
  have hLa a : StronglyAdapted 𝒢 (L a) := fun u => (continuous_forcingDiffusion a).comp_stronglyMeasurable (hMhatA u)
  have hLc a : ∀ᵐ ω ∂P, Continuous (fun u => L a u ω) := hMhatc.mono fun _ hc => (continuous_forcingDiffusion a).comp hc
  have hLGa a : StronglyAdapted (reverseFiltration mB mW T a) (L a) := fun u =>
    (continuous_forcingDiffusion a).comp_stronglyMeasurable (reverse_natural_adapted_initial mB mW T Mhat hMhatW a u)
  have hl a := matrixLocalIto_prefix_locality (negDriver_isBrownian (extendedReversal_isBrownianReal (hB a) T))
    (reverseFiltration mB mW T a) (signed_reverse_adapted mB mW T a)
    (signed_reverse_indep hB hW mB mW hBW T a)
    (fun u ω => forcingDiffusion (reverseMultiplicative M K T u ω) a) (L a)
    (ratio_forcing_adapted mB mW M K hMW hKW T a) (hLGa a)
    (ratio_forcing_continuous M K hMc T a) (hLc a)
  have ht a := matrixLocalIto_filtration_independent (negDriver_isBrownian (extendedReversal_isBrownianReal (hB a) T))
    (reverseFiltration mB mW T a) 𝒢 (signed_reverse_adapted mB mW T a) (hβa a)
    (signed_reverse_indep hB hW mB mW hBW T a) (hβi a) (L a) (hLGa a) (hLa a) (hLc a)
  filter_upwards [hprefix,ae_all_iff.mpr hl,ae_all_iff.mpr ht] with ω hp hl ht
  have hsum := matrixItoSum_eq_sum (fun a => negDriver_isBrownian (extendedReversal_isBrownianReal (hB a) T))
    𝒢 hβa hβi L hLa hLc T ω
  rw [hsum]
  apply Finset.sum_congr rfl
  intro a _
  apply (hl a T ?_ T le_rfl).trans (ht a T)
  intro u hu
  have hN := congrFun (congrFun (reverseMultiplicative_eq_unclipped M K T) u) ω
  exact congrArg (fun A : Matrix n n ℂ => forcingDiffusion A a) (hN.trans (hp u hu))

include hW mB mW hBW hMW hKW hMhatW hprefix in
theorem variation_terminal_reversal_to_solution
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω-B a s ω) inferInstance) (ℱ s) P)
    (μ : ℝ) (hMa : StronglyAdapted ℱ M) :
    variationProcess hB ℱ hBa hind M μ hMa hMc 0 K T =ᵐ[P]
      sourceForcingIntegral (fun a => negDriver_isBrownian (extendedReversal_isBrownianReal (hB a) T))
        𝒢 hβa hβi Mhat μ hMhatA hMhatc T := by
  have hcal := variation_terminal_reversal hB hW mB mW hBW ℱ hBa hind M K μ hMa hMW hKW hMc T
  have hn := reversedNoise_eq_common hB hW mB mW hBW M K hMW hKW hMc T 𝒢 hβa hβi Mhat hMhatA hMhatW hMhatc hprefix
  have hd := matrixTimeIntegral_prefix_congr
    (fun u ω => forcingDrift μ (reverseMultiplicative M K T u ω))
    (fun u ω => forcingDrift μ (Mhat u ω)) T (hprefix.mono fun ω hp u hu => by
      have hN := congrFun (congrFun (reverseMultiplicative_eq_unclipped M K T) u) ω
      exact congrArg (forcingDrift μ) (hN.trans (hp u hu)))
  have hs := sourceForcingIntegral_decomposition
    (fun a => negDriver_isBrownian (extendedReversal_isBrownianReal (hB a) T)) 𝒢 hβa hβi Mhat μ hMhatA hMhatc
  filter_upwards [hcal,hn,hd,hs] with ω hc hn hd hs
  exact hc.trans ((congrArg₂ (fun A D : Matrix n n ℂ => A+D) hn hd).trans (hs T).symm)

end Model

end MatrixBougerol.SourceForcingReversalTransfer
