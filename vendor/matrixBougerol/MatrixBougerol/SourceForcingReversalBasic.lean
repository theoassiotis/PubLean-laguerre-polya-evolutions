module

public import MatrixBougerol.MatrixInitialCoefficientIto
public import MatrixBougerol.ItoFiltrationIndependence
public import MatrixBougerol.IndependentItoReversal
public import MatrixBougerol.CanonicalItoDriverNeg

/-! Genuine matrix canonical-integral adapters for forcing reversal:
non-nested filtration transfer, initial two-sided multiplication, and reversal
of a matrix integrand known from an independent entire Gaussian path. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal
open MatrixBougerol.MatrixInitialCoefficientIto MatrixBougerol.MatrixItoProduct
open MatrixBougerol.MatrixProcessItoProduct MatrixBougerol.ComplexItoProduct
open MatrixBougerol.ContinuousMatrixItoProduct MatrixBougerol.ContinuousLocalItoLocality
open MatrixBougerol.ItoFiltrationIndependence MatrixBougerol.IndependentItoReversal
open MatrixBougerol.IndependentInitialEnlargement MatrixBougerol.ExtendedBrownianReversal
open MatrixBougerol.CanonicalItoDriverNeg

namespace MatrixBougerol.SourceForcingReversalBasic

variable {Ω n : Type*} [Fintype n] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}

theorem matrixLocalIto_filtration_independent (hB : IsBrownianReal B P)
    (ℱ 𝒢 : Filtration ℝ≥0 mΩ) (hBaF : StronglyAdapted ℱ B) (hBaG : StronglyAdapted 𝒢 B)
    (hindF : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (hindG : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (𝒢 s) P)
    (K : ℝ≥0 → Ω → Matrix n n ℂ) (hKaF : StronglyAdapted ℱ K) (hKaG : StronglyAdapted 𝒢 K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) :
    ∀ᵐ ω ∂P, ∀ T, matrixLocalIto hB ℱ hBaF hindF K hKaF hKc T ω =
      matrixLocalIto hB 𝒢 hBaG hindG K hKaG hKc T ω := by
  have he r i k := continuousLocalIto_filtration_independent hB ℱ 𝒢 hBaF hBaG hindF hindG
    (matrixEntryCoordinate K r i k) (matrixEntryCoordinate_adapted ℱ K hKaF r i k)
    (matrixEntryCoordinate_adapted 𝒢 K hKaG r i k) (matrixEntryCoordinate_continuous K hKc r i k)
  filter_upwards [ae_all_iff.mpr fun r => ae_all_iff.mpr fun i => ae_all_iff.mpr (he r i)] with ω he
  intro T
  apply Matrix.ext
  intro i k
  exact Complex.ext (he false i k T) (he true i k T)

theorem matrixLocalIto_initial_two_sided (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (C D : Ω → Matrix n n ℂ) (hC : StronglyMeasurable[ℱ 0] C) (hD : StronglyMeasurable[ℱ 0] D)
    (K : ℝ≥0 → Ω → Matrix n n ℂ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) :
    ∀ᵐ ω ∂P, ∀ T,
      matrixLocalIto hB ℱ hBa hind (fun t ω => C ω*K t ω*D ω)
        (right_adapted ℱ D hD _ (left_adapted ℱ C hC K hKa))
        (right_continuous D _ (left_continuous C K hKc)) T ω =
      C ω*matrixLocalIto hB ℱ hBa hind K hKa hKc T ω*D ω := by
  filter_upwards [matrixLocalIto_initial_left hB ℱ hBa hind C hC K hKa hKc,
    matrixLocalIto_initial_right hB ℱ hBa hind D hD (fun t ω => C ω*K t ω)
      (left_adapted ℱ C hC K hKa) (left_continuous C K hKc)] with ω hl hr
  intro T
  exact (hr T).trans (congrArg (fun A : Matrix n n ℂ => A*D ω) (hl T))

theorem matrixLocalIto_indistinguishable (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (K L : ℝ≥0 → Ω → Matrix n n ℂ) (hKa : StronglyAdapted ℱ K) (hLa : StronglyAdapted ℱ L)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (hLc : ∀ᵐ ω ∂P, Continuous (fun t => L t ω))
    (hKL : ∀ᵐ ω ∂P, ∀ t, K t ω=L t ω) :
    ∀ᵐ ω ∂P, ∀ T, matrixLocalIto hB ℱ hBa hind K hKa hKc T ω =
      matrixLocalIto hB ℱ hBa hind L hLa hLc T ω := by
  have he r i k := continuousLocalIto_indistinguishable hB ℱ hBa hind
    (matrixEntryCoordinate K r i k) (matrixEntryCoordinate L r i k)
    (matrixEntryCoordinate_adapted ℱ K hKa r i k) (matrixEntryCoordinate_adapted ℱ L hLa r i k)
    (matrixEntryCoordinate_continuous K hKc r i k) (matrixEntryCoordinate_continuous L hLc r i k)
    (hKL.mono fun ω h t => congrArg (entry r i k) (h t))
  filter_upwards [ae_all_iff.mpr fun r => ae_all_iff.mpr fun i => ae_all_iff.mpr (he r i)] with ω he
  intro T
  apply Matrix.ext
  intro i k
  exact Complex.ext (he false i k T) (he true i k T)

theorem matrixLocalIto_prefix_locality (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (K L : ℝ≥0 → Ω → Matrix n n ℂ) (hKa : StronglyAdapted ℱ K) (hLa : StronglyAdapted ℱ L)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (hLc : ∀ᵐ ω ∂P, Continuous (fun t => L t ω)) :
    ∀ᵐ ω ∂P, ∀ S, (∀ u ≤ S, K u ω=L u ω) → ∀ t ≤ S,
      matrixLocalIto hB ℱ hBa hind K hKa hKc t ω =
        matrixLocalIto hB ℱ hBa hind L hLa hLc t ω := by
  have he r i k := continuousLocalIto_prefix_locality hB ℱ hBa hind
    (matrixEntryCoordinate K r i k) (matrixEntryCoordinate L r i k)
    (matrixEntryCoordinate_adapted ℱ K hKa r i k) (matrixEntryCoordinate_adapted ℱ L hLa r i k)
    (matrixEntryCoordinate_continuous K hKc r i k) (matrixEntryCoordinate_continuous L hLc r i k)
  filter_upwards [ae_all_iff.mpr fun r => ae_all_iff.mpr fun i => ae_all_iff.mpr (he r i)] with ω he
  intro S hKL t ht
  apply Matrix.ext
  intro i k
  apply Complex.ext
  · exact he false i k S (fun u hu => congrArg (entry false i k) (hKL u hu)) t ht
  · exact he true i k S (fun u hu => congrArg (entry true i k) (hKL u hu)) t ht

theorem matrixLocalIto_neg_driver (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → Matrix n n ℂ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) :
    ∀ᵐ ω ∂P, ∀ T, matrixLocalIto (negDriver_isBrownian hB) ℱ
      (negDriver_adapted ℱ B hBa) (negDriver_increment_indep ℱ B hind) K hKa hKc T ω =
      -matrixLocalIto hB ℱ hBa hind K hKa hKc T ω := by
  have he r i k := continuousLocalIto_neg_driver hB ℱ hBa hind
    (matrixEntryCoordinate K r i k) (matrixEntryCoordinate_adapted ℱ K hKa r i k)
    (matrixEntryCoordinate_continuous K hKc r i k)
  filter_upwards [ae_all_iff.mpr fun r => ae_all_iff.mpr fun i => ae_all_iff.mpr (he r i)] with ω he
  intro T
  apply Matrix.ext
  intro i k
  exact Complex.ext (he false i k T) (he true i k T)

theorem matrixLocalIto_independent_reversal {I : Type*} {W : I → Ω → ℝ}
    (hB : IsBrownianReal B P) (hW : IsGaussianProcess W P)
    (mB : ∀ t, Measurable (B t)) (mW : ∀ i, Measurable (W i))
    (hBW : IndepFun (fun ω t => B t ω) (fun ω i => W i ω) P)
    (T : ℝ≥0) (K : ℝ≥0 → Ω → Matrix n n ℂ)
    (hK : ∀ t, StronglyMeasurable[MeasurableSpace.comap (fun ω i => W i ω) inferInstance] (K t))
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) :
    let mR := fun t => measurable_extendedReversal_eval mB T t
    let ℱ := enlargedFiltration mB mW
    let 𝒢 := enlargedFiltration mR mW
    let hKa : StronglyAdapted ℱ K := fun t => (hK t).mono le_sup_right
    let hKr : StronglyAdapted 𝒢 (fun t ω => K (T-t) ω) := fun t => (hK (T-t)).mono le_sup_right
    matrixLocalIto hB ℱ (stronglyAdapted_B mB mW)
      (fun _s _t hst => increment_indep_enlarged_past hB.toIsPreBrownianReal hW mB mW hBW hst)
      K hKa hKc T =ᵐ[P] fun ω =>
      -matrixLocalIto (extendedReversal_isBrownianReal hB T) 𝒢 (stronglyAdapted_B mR mW)
        (fun _s _t hst => increment_indep_enlarged_past
          (extendedReversal_isPreBrownianReal hB.toIsPreBrownianReal T) hW mR mW
          (indepFun_extendedReversal_wholePath hBW T) hst)
        (fun t ω => K (T-t) ω) hKr
        (hKc.mono fun _ hc => hc.comp (continuous_const.sub continuous_id)) T ω := by
  dsimp only
  have he r i k := independent_ito_reversal hB hW mB mW hBW T (matrixEntryCoordinate K r i k)
    (fun t => (continuous_entry r i k).comp_stronglyMeasurable (hK t))
    (matrixEntryCoordinate_continuous K hKc r i k)
  filter_upwards [ae_all_iff.mpr fun r => ae_all_iff.mpr fun i => ae_all_iff.mpr (he r i)] with ω he
  apply Matrix.ext
  intro i k
  apply Complex.ext
  · exact he false i k
  · exact he true i k

end MatrixBougerol.SourceForcingReversalBasic
