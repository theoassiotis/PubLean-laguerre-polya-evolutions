module

public import MatrixBougerol.ReverseVariationCoefficients
public import MatrixBougerol.MatrixProcessAdjoint

/-! # Actual reverse two-product Itô calculus

The supplied source equations are genuine local-Itô residuals. The adjoint
M equation and both matrix products are proved internally, without moments.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal
open MatrixBougerol.VariationIto MatrixBougerol.VariationCoefficients
open MatrixBougerol.VariationRegularity MatrixBougerol.ReverseVariationCoefficients
open MatrixBougerol.MatrixItoProduct MatrixBougerol.MatrixProcessItoProduct
open MatrixBougerol.HermitianForcingIntegral MatrixBougerol.MatrixProcessAdjoint

namespace MatrixBougerol.ReverseVariationIto

variable {Ω n : Type*} {mΩ : MeasurableSpace Ω} [Fintype n] [DecidableEq n]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- Any genuine Hermitian unsquared-source solution is transformed into the
actual forcing equation by M X M†. This conditional process-calculus result
requires no L², martingale, deterministic amplitude or moment premise. -/
theorem reverse_two_product_ito
    (B : (Bool × (n × n × Bool)) → ℝ≥0 → Ω → ℝ)
    (hB : ∀ a, IsBrownianReal (B a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ a b, a ≠ b → ∀ s t, s ≤ t →
      IndepFun (fun ω => B a t ω - B a s ω) (fun ω => B b t ω - B b s ω) P)
    (hjoint : ∀ a b, a ≠ b → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => (B a t ω - B a s ω, B b t ω - B b s ω)) inferInstance) (ℱ s) P)
    (ν μ : ℝ) (M X : ℝ≥0 → Ω → Matrix n n ℂ)
    (hMa : StronglyAdapted ℱ M) (hXa : StronglyAdapted ℱ X)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hXh : ∀ᵐ ω ∂P, ∀ t, (X t ω).IsHermitian)
    (hMI : ∀ r i k T, (fun ω => matrixEntryCoordinate M r i k T ω -
      matrixEntryCoordinate M r i k 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate (fun t ω => ν • M t ω) r i k u.toNNReal ω) =ᵐ[P]
      coordinateItoSum hB ℱ hBa hind (fun q t ω => forwardCoefficient (M t ω) q)
        (fun q t => (continuous_forwardCoefficient q).comp_stronglyMeasurable (hMa t))
        (fun q => hMc.mono fun _ hc => (continuous_forwardCoefficient q).comp hc) r i k T)
    (hXI : ∀ r i k T, (fun ω => matrixEntryCoordinate X r i k T ω -
      matrixEntryCoordinate X r i k 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate (fun t ω => sourceDrift ν μ (X t ω)) r i k u.toNNReal ω) =ᵐ[P]
      coordinateItoSum hB ℱ hBa hind (fun q t ω => sourceDiffusion (X t ω) q)
        (fun q t => (continuous_sourceDiffusion q).comp_stronglyMeasurable (hXa t))
        (fun q => hXc.mono fun _ hc => (continuous_sourceDiffusion q).comp hc) r i k T) :
    ∀ᵐ ω ∂P, ∀ T r i k,
      matrixEntryCoordinate (fun t ω => M t ω * X t ω * (M t ω)ᴴ) r i k T ω -
        matrixEntryCoordinate (fun t ω => M t ω * X t ω * (M t ω)ᴴ) r i k 0 ω =
      (∫ u in Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate (fun t ω => forcingDrift μ (M t ω)) r i k u.toNNReal ω) +
      coordinateItoSum hB ℱ hBa hind (fun q t ω => forcingCoefficient (M t ω) q)
        (fun q t => (continuous_forcingCoefficient q).comp_stronglyMeasurable (hMa t))
        (fun q => hMc.mono fun _ hc => (continuous_forcingCoefficient q).comp hc) r i k T ω := by
  let σ := fun q t ω => forwardCoefficient (M t ω) q
  let τ := fun q t ω => sourceDiffusion (X t ω) q
  have hσa q : StronglyAdapted ℱ (σ q) := fun t =>
    (continuous_forwardCoefficient q).comp_stronglyMeasurable (hMa t)
  have hτa q : StronglyAdapted ℱ (τ q) := fun t =>
    (continuous_sourceDiffusion q).comp_stronglyMeasurable (hXa t)
  have hσc q : ∀ᵐ ω ∂P, Continuous (fun t => σ q t ω) :=
    hMc.mono fun _ hc => (continuous_forwardCoefficient q).comp hc
  have hτc q : ∀ᵐ ω ∂P, Continuous (fun t => τ q t ω) :=
    hXc.mono fun _ hc => (continuous_sourceDiffusion q).comp hc
  have hdc := hMc.mono fun _ hc => hc.const_smul ν
  have hxc := hXc.mono fun _ hc => (continuous_sourceDrift ν μ).comp hc
  have hP := matrix_product_sde B hB ℱ hBa hind hcross hjoint M (fun t ω => ν • M t ω)
    X (fun t ω => sourceDrift ν μ (X t ω)) hMa hXa hMc hXc hdc hxc σ τ hσa hτa hσc hτc hMI hXI
  let P₁ := fun t ω => M t ω * X t ω
  let a₁ := fun t ω => firstDrift ν μ (M t ω) (X t ω)
  let σ₁ := fun q t ω => firstDiffusion (M t ω) (X t ω) q
  have hP₁a : StronglyAdapted ℱ P₁ := fun t => (hMa t).mul (hXa t)
  have hP₁c : ∀ᵐ ω ∂P, Continuous (fun t => P₁ t ω) := by
    filter_upwards [hMc,hXc] with ω hm hx
    exact hm.mul hx
  have ha₁c : ∀ᵐ ω ∂P, Continuous (fun t => a₁ t ω) := by
    filter_upwards [hMc,hXc] with ω hm hx
    exact (continuous_firstDrift ν μ).comp (hm.prodMk hx)
  have hσ₁a q : StronglyAdapted ℱ (σ₁ q) := fun t =>
    (continuous_firstDiffusion q).comp_stronglyMeasurable ((hMa t).prodMk (hXa t))
  have hσ₁c q : ∀ᵐ ω ∂P, Continuous (fun t => σ₁ q t ω) := by
    filter_upwards [hMc,hXc] with ω hm hx
    exact (continuous_firstDiffusion q).comp (hm.prodMk hx)
  have hP₁I r i k T : (fun ω => matrixEntryCoordinate P₁ r i k T ω -
      matrixEntryCoordinate P₁ r i k 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate a₁ r i k u.toNNReal ω) =ᵐ[P]
      coordinateItoSum hB ℱ hBa hind σ₁ hσ₁a hσ₁c r i k T := by
    filter_upwards [hP] with ω h
    have he := h T r i k
    change matrixEntryCoordinate P₁ r i k T ω - matrixEntryCoordinate P₁ r i k 0 ω =
      (∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate a₁ r i k u.toNNReal ω) +
        coordinateItoSum hB ℱ hBa hind σ₁ hσ₁a hσ₁c r i k T ω at he
    linarith only [he]
  have hMdI := matrix_adjoint_sde hB ℱ hBa hind σ hσa hσc M (fun t ω => ν • M t ω) hMI
  have hQ := matrix_product_sde B hB ℱ hBa hind hcross hjoint P₁ a₁
    (fun t ω => (M t ω)ᴴ) (fun t ω => (ν • M t ω)ᴴ)
    hP₁a (adjoint_adapted ℱ M hMa) hP₁c (adjoint_continuous M hMc)
    ha₁c (adjoint_continuous _ hdc) σ₁ (fun q t ω => (σ q t ω)ᴴ)
    hσ₁a (fun q => adjoint_adapted ℱ (σ q) (hσa q))
    hσ₁c (fun q => adjoint_continuous (σ q) (hσc q)) hP₁I hMdI
  let σ₂ := fun q t ω => P₁ t ω * (σ q t ω)ᴴ + σ₁ q t ω * (M t ω)ᴴ
  have hσ₂a q : StronglyAdapted ℱ (σ₂ q) := fun t =>
    ((hP₁a t).mul (adjoint_adapted ℱ (σ q) (hσa q) t)).add
      ((hσ₁a q t).mul (adjoint_adapted ℱ M hMa t))
  have hσ₂c q : ∀ᵐ ω ∂P, Continuous (fun t => σ₂ q t ω) := by
    filter_upwards [hP₁c,hMc,hσc q,hσ₁c q] with ω hp hm hs h1
    exact (hp.mul hs.matrix_conjTranspose).add (h1.mul hm.matrix_conjTranspose)
  have hnoise := coordinateItoSum_congr hB ℱ hBa hind σ₂
    (fun q t ω => forcingCoefficient (M t ω) q) hσ₂a
    (fun q t => (continuous_forcingCoefficient q).comp_stronglyMeasurable (hMa t)) hσ₂c
    (fun q => hMc.mono fun _ hc => (continuous_forcingCoefficient q).comp hc)
    (Eventually.of_forall fun ω t q => by
      change (M t ω * X t ω) * (forwardCoefficient (M t ω) q)ᴴ +
        firstDiffusion (M t ω) (X t ω) q * (M t ω)ᴴ = _
      rw [forwardCoefficient_adjoint]
      exact secondDiffusion_eq_forcing _ _ q)
  filter_upwards [hQ,hnoise,hXh] with ω hq hn hh
  intro T r i k
  refine (hq T r i k).trans ?_
  rw [hn T r i k]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun u => by
    have he : P₁ u.toNNReal ω * (ν • M u.toNNReal ω)ᴴ +
        a₁ u.toNNReal ω * (M u.toNNReal ω)ᴴ +
        ∑ q, σ₁ q u.toNNReal ω * (σ q u.toNNReal ω)ᴴ = forcingDrift μ (M u.toNNReal ω) := by
      simp only [σ, Matrix.conjTranspose_smul, star_trivial, forwardCoefficient_adjoint]
      exact secondDrift_eq_forcing ν μ _ _ (hh _)
    exact congrArg (fun A : Matrix n n ℂ => if r then (A i k).im else (A i k).re) he

end MatrixBougerol.ReverseVariationIto
