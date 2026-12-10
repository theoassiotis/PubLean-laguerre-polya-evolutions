module

public import MatrixBougerol.MatrixProcessItoProduct
public import MatrixBougerol.VariationRegularity

/-! Actual two-product Itô calculus for the Proposition 2.3 expression.
The standing inputs are genuine continuous adapted SDE representations;
no stochastic product, covariance, or variation formula is assumed. -/

@[expose] public section

open Set MeasureTheory ProbabilityTheory Filter Matrix
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal
open MatrixBougerol.MatrixItoProduct MatrixBougerol.MatrixProcessItoProduct
open MatrixBougerol.VariationCoefficients MatrixBougerol.VariationRegularity
open MatrixBougerol.HermitianForcingIntegral
open MatrixBougerol.ContinuousLocalItoLocality

namespace MatrixBougerol.VariationIto

/-- Literal finite sum of actual canonical scalar local Itô integrals. -/
noncomputable def coordinateItoSum {Ω n ι : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ι → ℝ≥0 → Ω → ℝ} (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (σ : ι → ℝ≥0 → Ω → Matrix n n ℂ)
    (hσa : ∀ j, StronglyAdapted ℱ (σ j))
    (hσc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => σ j t ω))
    (r : Bool) (i k : n) (T : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j)
    (matrixEntryCoordinate (σ j) r i k)
    (matrixEntryCoordinate_adapted ℱ (σ j) (hσa j) r i k)
    (matrixEntryCoordinate_continuous (σ j) (hσc j) r i k) T ω

/-- Indistinguishable continuous matrix integrands have the same genuine sum. -/
theorem coordinateItoSum_congr {Ω n ι : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype n] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ι → ℝ≥0 → Ω → ℝ} (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (σ τ : ι → ℝ≥0 → Ω → Matrix n n ℂ)
    (hσa : ∀ j, StronglyAdapted ℱ (σ j)) (hτa : ∀ j, StronglyAdapted ℱ (τ j))
    (hσc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => σ j t ω))
    (hτc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => τ j t ω))
    (hστ : ∀ᵐ ω ∂P, ∀ t j, σ j t ω = τ j t ω) :
    ∀ᵐ ω ∂P, ∀ T r i k,
      coordinateItoSum hB ℱ hBa hind σ hσa hσc r i k T ω =
        coordinateItoSum hB ℱ hBa hind τ hτa hτc r i k T ω := by
  have he j r i k := continuousLocalIto_indistinguishable (hB j) ℱ (hBa j) (hind j)
    (matrixEntryCoordinate (σ j) r i k) (matrixEntryCoordinate (τ j) r i k)
    (matrixEntryCoordinate_adapted ℱ _ (hσa j) r i k)
    (matrixEntryCoordinate_adapted ℱ _ (hτa j) r i k)
    (matrixEntryCoordinate_continuous _ (hσc j) r i k)
    (matrixEntryCoordinate_continuous _ (hτc j) r i k)
    (hστ.mono fun ω h t => congrArg (fun A : Matrix n n ℂ =>
      if r then (A i k).im else (A i k).re) (h t j))
  filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr fun r =>
    ae_all_iff.mpr fun i => ae_all_iff.mpr (he j r i)] with ω hω
  intro T r i k
  exact Finset.sum_congr rfl fun j _ => hω j r i k T

set_option backward.isDefEq.respectTransparency false in
/-- Whole-matrix interface to the proved genuine canonical product rule. -/
theorem matrix_product_sde
    {Ω n ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype n] [DecidableEq n] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (X a Y b : ℝ≥0 → Ω → Matrix n n ℂ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hac : ∀ᵐ ω ∂P, Continuous (fun t => a t ω))
    (hbc : ∀ᵐ ω ∂P, Continuous (fun t => b t ω))
    (σ τ : ι → ℝ≥0 → Ω → Matrix n n ℂ)
    (hσa : ∀ j, StronglyAdapted ℱ (σ j)) (hτa : ∀ j, StronglyAdapted ℱ (τ j))
    (hσc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => σ j t ω))
    (hτc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => τ j t ω))
    (hXI : ∀ r i k S, (fun ω => matrixEntryCoordinate X r i k S ω - matrixEntryCoordinate X r i k 0 ω -
      ∫ u in Ioc (0 : ℝ) (S : ℝ), matrixEntryCoordinate a r i k u.toNNReal ω) =ᵐ[P]
      coordinateItoSum hB ℱ hBa hind σ hσa hσc r i k S)
    (hYI : ∀ r i k S, (fun ω => matrixEntryCoordinate Y r i k S ω - matrixEntryCoordinate Y r i k 0 ω -
      ∫ u in Ioc (0 : ℝ) (S : ℝ), matrixEntryCoordinate b r i k u.toNNReal ω) =ᵐ[P]
      coordinateItoSum hB ℱ hBa hind τ hτa hτc r i k S) :
    ∀ᵐ ω ∂P, ∀ T r i k,
      matrixEntryCoordinate (fun t ω => X t ω * Y t ω) r i k T ω -
        matrixEntryCoordinate (fun t ω => X t ω * Y t ω) r i k 0 ω =
      (∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate (fun t ω =>
        X t ω * b t ω + a t ω * Y t ω + ∑ j, σ j t ω * τ j t ω) r i k u.toNNReal ω) +
      coordinateItoSum hB ℱ hBa hind (fun j t ω => X t ω * τ j t ω + σ j t ω * Y t ω)
        (fun j t => ((hXa t).mul (hτa j t)).add ((hσa j t).mul (hYa t)))
        (fun j => by filter_upwards [hXc, hYc, hσc j, hτc j] with ω hx hy hs ht; exact (hx.mul ht).add (hs.mul hy))
        r i k T ω := by
  exact matrix_process_product_ito B hB ℱ hBa hind hcross hjoint X a Y b
    (matrixEntryCoordinate_adapted ℱ X hXa) (matrixEntryCoordinate_adapted ℱ Y hYa)
    (matrixEntryCoordinate_continuous X hXc) (matrixEntryCoordinate_continuous Y hYc)
    (matrixEntryCoordinate_continuous a hac) (matrixEntryCoordinate_continuous b hbc) σ τ
    (fun j => matrixEntryCoordinate_adapted ℱ _ (hσa j))
    (fun j => matrixEntryCoordinate_adapted ℱ _ (hτa j))
    (fun j => matrixEntryCoordinate_continuous _ (hσc j))
    (fun j => matrixEntryCoordinate_continuous _ (hτc j)) hXI hYI

noncomputable def sandwich {Ω n : Type*} [Fintype n]
    (K A : ℝ≥0 → Ω → Matrix n n ℂ) : ℝ≥0 → Ω → Matrix n n ℂ :=
  fun t ω => K t ω * A t ω * (K t ω)ᴴ

lemma sandwich_adapted {Ω n : Type*} [Fintype n] [DecidableEq n] {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (K A : ℝ≥0 → Ω → Matrix n n ℂ)
    (hKa : StronglyAdapted ℱ K) (hAa : StronglyAdapted ℱ A) : StronglyAdapted ℱ (sandwich K A) :=
  fun t => ((hKa t).mul (hAa t)).mul
    ((continuous_id.matrix_conjTranspose : Continuous (fun X : Matrix n n ℂ => Xᴴ)).comp_stronglyMeasurable (hKa t))

lemma sandwich_continuous {Ω n : Type*} [Fintype n] [DecidableEq n] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (K A : ℝ≥0 → Ω → Matrix n n ℂ)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (hAc : ∀ᵐ ω ∂P, Continuous (fun t => A t ω)) :
    ∀ᵐ ω ∂P, Continuous (fun t => sandwich K A t ω) := by
  filter_upwards [hKc, hAc] with ω hk ha
  exact (hk.mul ha).mul hk.matrix_conjTranspose

lemma coefficient_adapted {Ω n : Type*} [Fintype n] [DecidableEq n] {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (F : (Matrix n n ℂ × Matrix n n ℂ × Matrix n n ℂ) → Matrix n n ℂ)
    (hF : Continuous F) (K M A : ℝ≥0 → Ω → Matrix n n ℂ)
    (hKa : StronglyAdapted ℱ K) (hMa : StronglyAdapted ℱ M) (hAa : StronglyAdapted ℱ A) :
    StronglyAdapted ℱ (fun t ω => F (K t ω, M t ω, A t ω)) :=
  fun t => hF.comp_stronglyMeasurable ((hKa t).prodMk ((hMa t).prodMk (hAa t)))

lemma coefficient_continuous {Ω n : Type*} [Fintype n] [DecidableEq n] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (F : (Matrix n n ℂ × Matrix n n ℂ × Matrix n n ℂ) → Matrix n n ℂ)
    (hF : Continuous F) (K M A : ℝ≥0 → Ω → Matrix n n ℂ)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hAc : ∀ᵐ ω ∂P, Continuous (fun t => A t ω)) :
    ∀ᵐ ω ∂P, Continuous (fun t => F (K t ω, M t ω, A t ω)) := by
  filter_upwards [hKc,hMc,hAc] with ω hk hm ha
  exact hF.comp (hk.prodMk (hm.prodMk ha))

/-- Actual first matrix product K A, with its canonical local-integral SDE. -/
theorem variation_first_product_ito
    {Ω n : Type*} {mΩ : MeasurableSpace Ω} [Fintype n] [DecidableEq n]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : (Bool × (n × n × Bool)) → ℝ≥0 → Ω → ℝ)
    (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (ν μ : ℝ) (K M A : ℝ≥0 → Ω → Matrix n n ℂ)
    (hKa : StronglyAdapted ℱ K) (hMa : StronglyAdapted ℱ M) (hAa : StronglyAdapted ℱ A)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hAc : ∀ᵐ ω ∂P, Continuous (fun t => A t ω))
    (hKI : ∀ r i k S, (fun ω => matrixEntryCoordinate K r i k S ω - matrixEntryCoordinate K r i k 0 ω -
      ∫ u in Ioc (0 : ℝ) (S : ℝ), matrixEntryCoordinate (fun t ω => (-ν) • K t ω) r i k u.toNNReal ω) =ᵐ[P]
      coordinateItoSum hB ℱ hBa hind (fun q t ω => inverseCoefficient (K t ω) q)
        (fun q t => (continuous_inverseCoefficient q).comp_stronglyMeasurable (hKa t))
        (fun q => hKc.mono fun _ hc => (continuous_inverseCoefficient q).comp hc) r i k S)
    (hAI : ∀ r i k S, (fun ω => matrixEntryCoordinate A r i k S ω - matrixEntryCoordinate A r i k 0 ω -
      ∫ u in Ioc (0 : ℝ) (S : ℝ), matrixEntryCoordinate (fun t ω => forcingDrift μ (M t ω)) r i k u.toNNReal ω) =ᵐ[P]
      coordinateItoSum hB ℱ hBa hind (fun q t ω => forcingCoefficient (M t ω) q)
        (fun q t => (continuous_forcingCoefficient q).comp_stronglyMeasurable (hMa t))
        (fun q => hMc.mono fun _ hc => (continuous_forcingCoefficient q).comp hc) r i k S) :
    ∀ᵐ ω ∂P, ∀ T r i k,
      matrixEntryCoordinate (fun t ω => K t ω * A t ω) r i k T ω -
        matrixEntryCoordinate (fun t ω => K t ω * A t ω) r i k 0 ω =
      (∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate (fun t ω =>
        firstProductDrift ν μ (K t ω) (M t ω) (A t ω)) r i k u.toNNReal ω) +
      coordinateItoSum hB ℱ hBa hind (fun q t ω => firstProductDiffusion (K t ω) (M t ω) (A t ω) q)
        (fun q t => (continuous_firstProductDiffusion q).comp_stronglyMeasurable ((hKa t).prodMk ((hMa t).prodMk (hAa t))))
        (fun q => by filter_upwards [hKc,hMc,hAc] with ω hk hm ha; exact
          (continuous_firstProductDiffusion q).comp (hk.prodMk (hm.prodMk ha))) r i k T ω := by
  have hdkc : ∀ᵐ ω ∂P, Continuous (fun t => (-ν) • K t ω) := hKc.mono fun _ hc => hc.const_smul (-ν)
  have hdac : ∀ᵐ ω ∂P, Continuous (fun t => forcingDrift μ (M t ω)) := hMc.mono fun _ hc => (continuous_forcingDrift μ).comp hc
  exact matrix_product_sde B hB ℱ hBa hind hcross hjoint K (fun t ω => (-ν) • K t ω)
    A (fun t ω => forcingDrift μ (M t ω)) hKa hAa hKc hAc hdkc hdac
    (fun q t ω => inverseCoefficient (K t ω) q) (fun q t ω => forcingCoefficient (M t ω) q)
    (fun q t => (continuous_inverseCoefficient q).comp_stronglyMeasurable (hKa t))
    (fun q t => (continuous_forcingCoefficient q).comp_stronglyMeasurable (hMa t))
    (fun q => hKc.mono fun _ hc => (continuous_inverseCoefficient q).comp hc)
    (fun q => hMc.mono fun _ hc => (continuous_forcingCoefficient q).comp hc) hKI hAI

/-- Two actual products, with the complete unreduced coefficient sums. -/
theorem variation_raw_two_product_ito
    {Ω n : Type*} {mΩ : MeasurableSpace Ω} [Fintype n] [DecidableEq n]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : (Bool × (n × n × Bool)) → ℝ≥0 → Ω → ℝ)
    (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (ν μ : ℝ) (K M A : ℝ≥0 → Ω → Matrix n n ℂ)
    (hKa : StronglyAdapted ℱ K) (hMa : StronglyAdapted ℱ M) (hAa : StronglyAdapted ℱ A)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hAc : ∀ᵐ ω ∂P, Continuous (fun t => A t ω))
    (hKI : ∀ r i k S, (fun ω => matrixEntryCoordinate K r i k S ω - matrixEntryCoordinate K r i k 0 ω -
      ∫ u in Ioc (0 : ℝ) (S : ℝ), matrixEntryCoordinate (fun t ω => (-ν) • K t ω) r i k u.toNNReal ω) =ᵐ[P]
      coordinateItoSum hB ℱ hBa hind (fun q t ω => inverseCoefficient (K t ω) q)
        (fun q t => (continuous_inverseCoefficient q).comp_stronglyMeasurable (hKa t))
        (fun q => hKc.mono fun _ hc => (continuous_inverseCoefficient q).comp hc) r i k S)
    (hAI : ∀ r i k S, (fun ω => matrixEntryCoordinate A r i k S ω - matrixEntryCoordinate A r i k 0 ω -
      ∫ u in Ioc (0 : ℝ) (S : ℝ), matrixEntryCoordinate (fun t ω => forcingDrift μ (M t ω)) r i k u.toNNReal ω) =ᵐ[P]
      coordinateItoSum hB ℱ hBa hind (fun q t ω => forcingCoefficient (M t ω) q)
        (fun q t => (continuous_forcingCoefficient q).comp_stronglyMeasurable (hMa t))
        (fun q => hMc.mono fun _ hc => (continuous_forcingCoefficient q).comp hc) r i k S)
    (hKadjI : ∀ r i k S, (fun ω => matrixEntryCoordinate (fun t ω => (K t ω)ᴴ) r i k S ω -
      matrixEntryCoordinate (fun t ω => (K t ω)ᴴ) r i k 0 ω - ∫ u in Ioc (0 : ℝ) (S : ℝ),
        matrixEntryCoordinate (fun t ω => (-ν) • (K t ω)ᴴ) r i k u.toNNReal ω) =ᵐ[P]
      coordinateItoSum hB ℱ hBa hind (fun q t ω => inverseAdjointCoefficient (K t ω) q)
        (fun q t => (continuous_inverseAdjointCoefficient q).comp_stronglyMeasurable (hKa t))
        (fun q => hKc.mono fun _ hc => (continuous_inverseAdjointCoefficient q).comp hc) r i k S) :
    ∀ᵐ ω ∂P, ∀ T r i k,
      matrixEntryCoordinate (sandwich K A) r i k T ω - matrixEntryCoordinate (sandwich K A) r i k 0 ω =
      (∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate (fun t ω =>
        secondProductDrift ν μ (K t ω) (M t ω) (A t ω)) r i k u.toNNReal ω) +
      coordinateItoSum hB ℱ hBa hind (fun q t ω => secondProductDiffusion (K t ω) (M t ω) (A t ω) q)
        (fun q => coefficient_adapted ℱ _ (continuous_secondProductDiffusion q) K M A hKa hMa hAa)
        (fun q => coefficient_continuous _ (continuous_secondProductDiffusion q) K M A hKc hMc hAc) r i k T ω := by
  let Z := fun t ω => (K t ω, M t ω, A t ω)
  have hZa : StronglyAdapted ℱ Z := fun t => (hKa t).prodMk ((hMa t).prodMk (hAa t))
  have hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω) := by
    filter_upwards [hKc, hMc, hAc] with ω hk hm ha
    exact hk.prodMk (hm.prodMk ha)
  let σD := fun q t ω => inverseAdjointCoefficient (K t ω) q
  have hσDa q : StronglyAdapted ℱ (σD q) := fun t => (continuous_inverseAdjointCoefficient q).comp_stronglyMeasurable (hKa t)
  have hσDc q : ∀ᵐ ω ∂P, Continuous (fun t => σD q t ω) := hKc.mono fun _ hc => (continuous_inverseAdjointCoefficient q).comp hc
  have h1 := variation_first_product_ito B hB ℱ hBa hind hcross hjoint ν μ K M A
    hKa hMa hAa hKc hMc hAc hKI hAI
  let L := fun t ω => K t ω * A t ω
  let dL := fun t ω => firstProductDrift ν μ (K t ω) (M t ω) (A t ω)
  let σL := fun q t ω => firstProductDiffusion (K t ω) (M t ω) (A t ω) q
  have hLa : StronglyAdapted ℱ L := fun t => (hKa t).mul (hAa t)
  have hLc : ∀ᵐ ω ∂P, Continuous (fun t => L t ω) := by
    filter_upwards [hKc, hAc] with ω hk ha; exact hk.mul ha
  have hdLc : ∀ᵐ ω ∂P, Continuous (fun t => dL t ω) :=
    hZc.mono fun _ hc => (continuous_firstProductDrift ν μ).comp hc
  have hσLa q : StronglyAdapted ℱ (σL q) := fun t => (continuous_firstProductDiffusion q).comp_stronglyMeasurable (hZa t)
  have hσLc q : ∀ᵐ ω ∂P, Continuous (fun t => σL q t ω) := hZc.mono fun _ hc => (continuous_firstProductDiffusion q).comp hc
  have hLI r i k S : (fun ω => matrixEntryCoordinate L r i k S ω - matrixEntryCoordinate L r i k 0 ω -
      ∫ u in Ioc (0 : ℝ) (S : ℝ), matrixEntryCoordinate dL r i k u.toNNReal ω) =ᵐ[P]
      coordinateItoSum hB ℱ hBa hind σL hσLa hσLc r i k S := by
    filter_upwards [h1] with ω hω
    have he := hω S r i k
    change matrixEntryCoordinate L r i k S ω - matrixEntryCoordinate L r i k 0 ω =
      (∫ u in Ioc (0 : ℝ) (S : ℝ), matrixEntryCoordinate dL r i k u.toNNReal ω) + _ at he
    exact sub_eq_iff_eq_add.mpr (he.trans (add_comm _ _))
  let D := fun t ω => (K t ω)ᴴ
  have hDa : StronglyAdapted ℱ D := fun t =>
    (continuous_id.matrix_conjTranspose : Continuous (fun X : Matrix n n ℂ => Xᴴ)).comp_stronglyMeasurable (hKa t)
  have hDc : ∀ᵐ ω ∂P, Continuous (fun t => D t ω) := hKc.mono fun _ hc => hc.matrix_conjTranspose
  have hddc : ∀ᵐ ω ∂P, Continuous (fun t => (-ν) • D t ω) := hDc.mono fun _ hc => hc.const_smul (-ν)
  have h2 := matrix_product_sde B hB ℱ hBa hind hcross hjoint L dL D (fun t ω => (-ν) • D t ω)
    hLa hDa hLc hDc hdLc hddc σL σD hσLa hσDa hσLc hσDc hLI hKadjI
  exact h2



theorem variation_two_product_ito
    {Ω n : Type*} {mΩ : MeasurableSpace Ω} [Fintype n] [DecidableEq n]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : (Bool × (n × n × Bool)) → ℝ≥0 → Ω → ℝ)
    (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (ν μ : ℝ) (K M A : ℝ≥0 → Ω → Matrix n n ℂ)
    (hKa : StronglyAdapted ℱ K) (hMa : StronglyAdapted ℱ M) (hAa : StronglyAdapted ℱ A)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hAc : ∀ᵐ ω ∂P, Continuous (fun t => A t ω))
    (hKM : ∀ᵐ ω ∂P, ∀ t, K t ω * M t ω = 1)
    (hAh : ∀ᵐ ω ∂P, ∀ t, (A t ω).IsHermitian)
    (hKI : ∀ r i k S, (fun ω => matrixEntryCoordinate K r i k S ω - matrixEntryCoordinate K r i k 0 ω -
      ∫ u in Ioc (0 : ℝ) (S : ℝ), matrixEntryCoordinate (fun t ω => (-ν) • K t ω) r i k u.toNNReal ω) =ᵐ[P]
      coordinateItoSum hB ℱ hBa hind (fun q t ω => inverseCoefficient (K t ω) q)
        (fun q t => (continuous_inverseCoefficient q).comp_stronglyMeasurable (hKa t))
        (fun q => hKc.mono fun _ hc => (continuous_inverseCoefficient q).comp hc) r i k S)
    (hAI : ∀ r i k S, (fun ω => matrixEntryCoordinate A r i k S ω - matrixEntryCoordinate A r i k 0 ω -
      ∫ u in Ioc (0 : ℝ) (S : ℝ), matrixEntryCoordinate (fun t ω => forcingDrift μ (M t ω)) r i k u.toNNReal ω) =ᵐ[P]
      coordinateItoSum hB ℱ hBa hind (fun q t ω => forcingCoefficient (M t ω) q)
        (fun q t => (continuous_forcingCoefficient q).comp_stronglyMeasurable (hMa t))
        (fun q => hMc.mono fun _ hc => (continuous_forcingCoefficient q).comp hc) r i k S)
    (hKadjI : ∀ r i k S, (fun ω => matrixEntryCoordinate (fun t ω => (K t ω)ᴴ) r i k S ω -
      matrixEntryCoordinate (fun t ω => (K t ω)ᴴ) r i k 0 ω - ∫ u in Ioc (0 : ℝ) (S : ℝ),
        matrixEntryCoordinate (fun t ω => (-ν) • (K t ω)ᴴ) r i k u.toNNReal ω) =ᵐ[P]
      coordinateItoSum hB ℱ hBa hind (fun q t ω => inverseAdjointCoefficient (K t ω) q)
        (fun q t => (continuous_inverseAdjointCoefficient q).comp_stronglyMeasurable (hKa t))
        (fun q => hKc.mono fun _ hc => (continuous_inverseAdjointCoefficient q).comp hc) r i k S) :
    ∀ᵐ ω ∂P, ∀ T r i k,
      matrixEntryCoordinate (sandwich K A) r i k T ω - matrixEntryCoordinate (sandwich K A) r i k 0 ω =
      (∫ u in Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate (fun t ω => sourceDrift ν μ (sandwich K A t ω)) r i k u.toNNReal ω) +
      coordinateItoSum hB ℱ hBa hind (fun q t ω => sourceDiffusion (sandwich K A t ω) q)
        (fun q t => (continuous_sourceDiffusion q).comp_stronglyMeasurable (sandwich_adapted ℱ K A hKa hAa t))
        (fun q => (sandwich_continuous K A hKc hAc).mono fun _ hc => (continuous_sourceDiffusion q).comp hc)
        r i k T ω := by
  have h2 := variation_raw_two_product_ito B hB ℱ hBa hind hcross hjoint ν μ K M A
    hKa hMa hAa hKc hMc hAc hKI hAI hKadjI
  let σ2 := fun q t ω => secondProductDiffusion (K t ω) (M t ω) (A t ω) q
  let σS := fun q t ω => sourceDiffusion (sandwich K A t ω) q
  have hσ2a q : StronglyAdapted ℱ (σ2 q) := coefficient_adapted ℱ _ (continuous_secondProductDiffusion q) K M A hKa hMa hAa
  have hσ2c q : ∀ᵐ ω ∂P, Continuous (fun t => σ2 q t ω) := coefficient_continuous _ (continuous_secondProductDiffusion q) K M A hKc hMc hAc
  have hσSa q : StronglyAdapted ℱ (σS q) := fun t => (continuous_sourceDiffusion q).comp_stronglyMeasurable (sandwich_adapted ℱ K A hKa hAa t)
  have hσSc q : ∀ᵐ ω ∂P, Continuous (fun t => σS q t ω) :=
    (sandwich_continuous K A hKc hAc).mono fun _ hc => (continuous_sourceDiffusion q).comp hc
  have hσeq : ∀ᵐ ω ∂P, ∀ t q, σ2 q t ω = σS q t ω :=
    hKM.mono fun ω h t q => secondProductDiffusion_eq_source (K t ω) (M t ω) (A t ω) (h t) q
  have heq := coordinateItoSum_congr hB ℱ hBa hind σ2 σS hσ2a hσSa hσ2c hσSc hσeq
  filter_upwards [h2, heq, hKM, hAh] with ω hω hi hkm hah
  intro T r i k
  have he := hω T r i k
  change matrixEntryCoordinate (sandwich K A) r i k T ω - matrixEntryCoordinate (sandwich K A) r i k 0 ω =
    (∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate (fun t ω =>
      secondProductDrift ν μ (K t ω) (M t ω) (A t ω)) r i k u.toNNReal ω) +
    coordinateItoSum hB ℱ hBa hind σ2 hσ2a hσ2c r i k T ω at he
  rw [hi T r i k] at he
  refine he.trans (congrArg (fun z : ℝ => z + coordinateItoSum hB ℱ hBa hind σS hσSa hσSc r i k T ω) ?_)
  apply integral_congr_ae
  exact Eventually.of_forall fun u => congrArg (fun X : Matrix n n ℂ => if r then (X i k).im else (X i k).re)
    (secondProductDrift_eq_sourceDrift ν μ (K u.toNNReal ω) (M u.toNNReal ω) (A u.toNNReal ω) (hkm _) (hah _))

end MatrixBougerol.VariationIto
