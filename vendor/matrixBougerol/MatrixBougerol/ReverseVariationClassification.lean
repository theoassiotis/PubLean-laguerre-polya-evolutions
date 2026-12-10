module

public import MatrixBougerol.ReverseVariationIto
public import MatrixBougerol.VariationInputEquations

/-! # No-moment reverse variation classification

Comparison uses identical actual canonical forcing integrals and continuous
versions. No L² or local-martingale upgrade is assumed.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal
open MatrixBougerol.VariationIto MatrixBougerol.VariationCoefficients
open MatrixBougerol.VariationRegularity MatrixBougerol.ReverseVariationCoefficients
open MatrixBougerol.MatrixItoProduct MatrixBougerol.MatrixProcessItoProduct
open MatrixBougerol.HermitianForcingIntegral MatrixBougerol.VariationProcess
open MatrixBougerol.VariationInputEquations MatrixBougerol.ReverseVariationIto

namespace MatrixBougerol.ReverseVariationClassification

variable {Ω n ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype n] [DecidableEq n]
  {P : Measure Ω} [IsProbabilityMeasure P]

omit [DecidableEq n] in
/-- Two continuous processes with the same actual canonical drift and noise
integrals and initial value are indistinguishable. Coefficients here are
literal processes, not functions of the candidate solutions. -/
lemma eq_of_same_canonical_integrals [Fintype ι]
    {B : ι → ℝ≥0 → Ω → ℝ} (hB : ∀ a, IsBrownianReal (B a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
    (X Y a : ℝ≥0 → Ω → Matrix n n ℂ)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) (h0 : X 0 =ᵐ[P] Y 0)
    (σ : ι → ℝ≥0 → Ω → Matrix n n ℂ) (hσa : ∀ q, StronglyAdapted ℱ (σ q))
    (hσc : ∀ q, ∀ᵐ ω ∂P, Continuous (fun t => σ q t ω))
    (hXI : ∀ r i k T, (fun ω => matrixEntryCoordinate X r i k T ω -
      matrixEntryCoordinate X r i k 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate a r i k u.toNNReal ω) =ᵐ[P]
      coordinateItoSum hB ℱ hBa hind σ hσa hσc r i k T)
    (hYI : ∀ r i k T, (fun ω => matrixEntryCoordinate Y r i k T ω -
      matrixEntryCoordinate Y r i k 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate a r i k u.toNNReal ω) =ᵐ[P]
      coordinateItoSum hB ℱ hBa hind σ hσa hσc r i k T) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω := by
  have hf (r i k T) : matrixEntryCoordinate X r i k T =ᵐ[P] matrixEntryCoordinate Y r i k T := by
    filter_upwards [hXI r i k T, hYI r i k T, h0] with ω hx hy hzero
    have hz : matrixEntryCoordinate X r i k 0 ω = matrixEntryCoordinate Y r i k 0 ω :=
      congrArg (fun A : Matrix n n ℂ => if r then (A i k).im else (A i k).re) hzero
    linarith only [hx,hy,hz]
  have hi (r i k) := continuous_process_indistinguishable
    (matrixEntryCoordinate X r i k) (matrixEntryCoordinate Y r i k)
    (matrixEntryCoordinate_continuous X hXc r i k)
    (matrixEntryCoordinate_continuous Y hYc r i k) (hf r i k)
  filter_upwards [ae_all_iff.mpr fun r => ae_all_iff.mpr fun i => ae_all_iff.mpr (hi r i)] with ω hω
  intro t
  ext i k
  apply Complex.ext
  · exact hω false i k t
  · exact hω true i k t

/-- A genuine continuous adapted Hermitian unsquared-source solution has
exactly the source variation formula, without any moment premise. The
multiplicative process is supplied with its actual SDE and inverse relation;
closed source construction produces those inputs independently. -/
theorem source_eq_variation
    (B : (Bool × (n × n × Bool)) → ℝ≥0 → Ω → ℝ)
    (hB : ∀ a, IsBrownianReal (B a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ a b, a ≠ b → ∀ s t, s ≤ t →
      IndepFun (fun ω => B a t ω - B a s ω) (fun ω => B b t ω - B b s ω) P)
    (hjoint : ∀ a b, a ≠ b → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => (B a t ω - B a s ω, B b t ω - B b s ω)) inferInstance) (ℱ s) P)
    (ν μ : ℝ) (M K X : ℝ≥0 → Ω → Matrix n n ℂ)
    (X₀ : Matrix n n ℂ)
    (hM0 : ∀ᵐ ω ∂P, M 0 ω = 1) (hX0 : ∀ᵐ ω ∂P, X 0 ω = X₀)
    (hKM : ∀ᵐ ω ∂P, ∀ t, K t ω * M t ω = 1)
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
    ∀ᵐ ω ∂P, ∀ t, X t ω = variationProcess (fun a => hB (false,a)) ℱ
      (fun a => hBa (false,a)) (fun a => hind (false,a)) M μ hMa hMc X₀ K t ω := by
  let A := interiorProcess (fun a => hB (false,a)) ℱ (fun a => hBa (false,a))
    (fun a => hind (false,a)) M μ hMa hMc X₀
  let Q := fun t ω => M t ω * X t ω * (M t ω)ᴴ
  have hAc : ∀ᵐ ω ∂P, Continuous (fun t => A t ω) :=
    interiorProcess_continuous (fun a => hB (false,a)) ℱ (fun a => hBa (false,a))
      (fun a => hind (false,a)) M μ hMa hMc X₀
  have hQc : ∀ᵐ ω ∂P, Continuous (fun t => Q t ω) := by
    filter_upwards [hMc,hXc] with ω hm hx
    exact (hm.mul hx).mul hm.matrix_conjTranspose
  have hrev := reverse_two_product_ito B hB ℱ hBa hind hcross hjoint ν μ M X
    hMa hXa hMc hXc hXh hMI hXI
  have hQI r i k T : (fun ω => matrixEntryCoordinate Q r i k T ω -
      matrixEntryCoordinate Q r i k 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate (fun t ω => forcingDrift μ (M t ω)) r i k u.toNNReal ω) =ᵐ[P]
      coordinateItoSum hB ℱ hBa hind (fun q t ω => forcingCoefficient (M t ω) q)
        (fun q t => (continuous_forcingCoefficient q).comp_stronglyMeasurable (hMa t))
        (fun q => hMc.mono fun _ hc => (continuous_forcingCoefficient q).comp hc) r i k T := by
    filter_upwards [hrev] with ω hω
    have h := hω T r i k
    linarith only [h]
  have hAI := interior_common_residual B hB ℱ hBa hind M μ hMa hMc X₀
  have hA0 : ∀ᵐ ω ∂P, A 0 ω = X₀ := by
    filter_upwards [(sourceForcingIntegral_spec (fun a => hB (false,a)) ℱ
      (fun a => hBa (false,a)) (fun a => hind (false,a)) M μ hMa hMc).2] with ω hω
    change X₀ + sourceForcingIntegral _ _ _ _ _ _ _ _ 0 ω = X₀
    rw [hω.2.1, add_zero]
  have hQ0A : Q 0 =ᵐ[P] A 0 := by
    filter_upwards [hM0,hX0,hA0] with ω hm hx ha
    change M 0 ω * X 0 ω * (M 0 ω)ᴴ = A 0 ω
    rw [hm,hx,ha,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
  have hQA := eq_of_same_canonical_integrals hB ℱ hBa hind Q A
    (fun t ω => forcingDrift μ (M t ω)) hQc hAc hQ0A
    (fun q t ω => forcingCoefficient (M t ω) q)
    (fun q t => (continuous_forcingCoefficient q).comp_stronglyMeasurable (hMa t))
    (fun q => hMc.mono fun _ hc => (continuous_forcingCoefficient q).comp hc) hQI hAI
  filter_upwards [hQA,hKM] with ω hqa hkm
  intro t
  have hstar := conjTranspose_inverse_product (K t ω) (M t ω) (hkm t)
  have he := congrArg (fun C : Matrix n n ℂ => K t ω * C * (K t ω)ᴴ) (hqa t)
  have hl : K t ω * Q t ω * (K t ω)ᴴ = X t ω := by
    change K t ω * (M t ω * X t ω * (M t ω)ᴴ) * (K t ω)ᴴ = X t ω
    calc
      _ = (K t ω * M t ω) * X t ω * ((M t ω)ᴴ * (K t ω)ᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hkm t,hstar,Matrix.one_mul,Matrix.mul_one]
  exact hl.symm.trans he

end MatrixBougerol.ReverseVariationClassification
