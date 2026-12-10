module

public import MatrixBougerol.ReverseVariationClassification
public import MatrixBougerol.VariationSDEConstruction

/-! # Unrestricted Hermitian unsquared-source pathwise uniqueness

The auxiliary multiplicative matrix and inverse are constructed internally.
The candidate source processes need no moment bounds.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal
open MatrixBougerol.VariationIto MatrixBougerol.VariationCoefficients
open MatrixBougerol.VariationRegularity MatrixBougerol.ReverseVariationCoefficients
open MatrixBougerol.MatrixItoProduct MatrixBougerol.MatrixProcessItoProduct
open MatrixBougerol.JointSourceMatrices MatrixBougerol.MatrixNoiseEmbedding
open MatrixBougerol.VariationProcess MatrixBougerol.ReverseVariationClassification
open MatrixBougerol.FiniteBrownianFiltration

namespace MatrixBougerol.ReverseVariationSource

variable {Ω n : Type*} {mΩ : MeasurableSpace Ω} [Fintype n] [DecidableEq n]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- Actual W-only forward residuals embed into the common W/B integral sum. -/
lemma forward_common_residual
    (B : (Bool × (n × n × Bool)) → ℝ≥0 → Ω → ℝ)
    (hB : ∀ a, IsBrownianReal (B a) P) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
    (ν : ℝ) (M : ℝ≥0 → Ω → Matrix n n ℂ)
    (hMa : StronglyAdapted ℱ M) (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hMres : ∀ r i k T, (fun ω => matrixEntryCoordinate M r i k T ω -
      matrixEntryCoordinate M r i k 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate (fun t ω => ν • M t ω) r i k u.toNNReal ω) =ᵐ[P]
      matrixIntegralValue (fun a => B (true,a)) (fun a => hB (true,a)) ℱ
        (fun a => hBa (true,a)) (fun a => hind (true,a)) forwardDiffusion
        continuous_forwardDiffusion M hMa hMc r i k T) :
    ∀ r i k T, (fun ω => matrixEntryCoordinate M r i k T ω -
      matrixEntryCoordinate M r i k 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate (fun t ω => ν • M t ω) r i k u.toNNReal ω) =ᵐ[P]
      coordinateItoSum hB ℱ hBa hind (fun q t ω => forwardCoefficient (M t ω) q)
        (fun q t => (continuous_forwardCoefficient q).comp_stronglyMeasurable (hMa t))
        (fun q => hMc.mono fun _ hc => (continuous_forwardCoefficient q).comp hc) r i k T := by
  let σ := fun a t ω => forwardDiffusion a (M t ω)
  have hσa a : StronglyAdapted ℱ (σ a) := fun t =>
    (continuous_forwardDiffusion a).comp_stronglyMeasurable (hMa t)
  have hσc a : ∀ᵐ ω ∂P, Continuous (fun t => σ a t ω) :=
    hMc.mono fun _ hc => (continuous_forwardDiffusion a).comp hc
  have ht := tagged_matrix_sde B hB ℱ hBa hind true σ hσa hσc M
    (fun t ω => ν • M t ω) (by
      intro r i k T
      exact hMres r i k T)
  have he : taggedMatrixCoeff true σ = (fun q t ω => forwardCoefficient (M t ω) q) := by
    funext q t ω
    rcases q with ⟨b,a⟩
    cases b <;> rfl
  have hc := coordinateItoSum_congr hB ℱ hBa hind (taggedMatrixCoeff true σ)
    (fun q t ω => forwardCoefficient (M t ω) q)
    (taggedMatrixCoeff_adapted ℱ true σ hσa)
    (fun q t => (continuous_forwardCoefficient q).comp_stronglyMeasurable (hMa t))
    (taggedMatrixCoeff_continuous true σ hσc)
    (fun q => hMc.mono fun _ hm => (continuous_forwardCoefficient q).comp hm)
    (Eventually.of_forall fun ω t q => congrFun (congrFun (congrFun he q) t) ω)
  intro r i k T
  exact (ht r i k T).trans (hc.mono fun _ h => h T r i k)

/-- Pathwise uniqueness among all continuous adapted Hermitian genuine
unsquared-source solutions in the common Brownian model. No moment or
source-multiplicative-existence premise is imposed on either candidate. -/
theorem unsquared_source_pathwise_unique
    (B : (Bool × (n × n × Bool)) → ℝ≥0 → Ω → ℝ)
    (hB : ∀ a, IsBrownianReal (B a) P) (mB : ∀ a t, Measurable (B a t))
    (hpath : iIndepFun (fun a ω t => B a t ω) P) (ν μ : ℝ) (X₀ : Matrix n n ℂ)
    (X Y : ℝ≥0 → Ω → Matrix n n ℂ)
    (hXa : StronglyAdapted (naturalFiltration mB) X)
    (hYa : StronglyAdapted (naturalFiltration mB) Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hXh : ∀ᵐ ω ∂P, ∀ t, (X t ω).IsHermitian)
    (hYh : ∀ᵐ ω ∂P, ∀ t, (Y t ω).IsHermitian)
    (hX0 : ∀ᵐ ω ∂P, X 0 ω = X₀) (hY0 : ∀ᵐ ω ∂P, Y 0 ω = X₀)
    (hXI : ∀ r i k T, (fun ω => matrixEntryCoordinate X r i k T ω -
      matrixEntryCoordinate X r i k 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate (fun t ω => sourceDrift ν μ (X t ω)) r i k u.toNNReal ω) =ᵐ[P]
      coordinateItoSum hB (naturalFiltration mB) (stronglyAdapted_coordinate mB)
        (VariationSDEConstruction.driver_increment_indep_past B hB mB hpath)
        (fun q t ω => sourceDiffusion (X t ω) q)
        (fun q t => (continuous_sourceDiffusion q).comp_stronglyMeasurable (hXa t))
        (fun q => hXc.mono fun _ hc => (continuous_sourceDiffusion q).comp hc) r i k T)
    (hYI : ∀ r i k T, (fun ω => matrixEntryCoordinate Y r i k T ω -
      matrixEntryCoordinate Y r i k 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate (fun t ω => sourceDrift ν μ (Y t ω)) r i k u.toNNReal ω) =ᵐ[P]
      coordinateItoSum hB (naturalFiltration mB) (stronglyAdapted_coordinate mB)
        (VariationSDEConstruction.driver_increment_indep_past B hB mB hpath)
        (fun q t ω => sourceDiffusion (Y t ω) q)
        (fun q t => (continuous_sourceDiffusion q).comp_stronglyMeasurable (hYa t))
        (fun q => hYc.mono fun _ hc => (continuous_sourceDiffusion q).comp hc) r i k T) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω := by
  let ℱ := naturalFiltration mB
  let hBa := stronglyAdapted_coordinate mB
  let hind := VariationSDEConstruction.driver_increment_indep_past B hB mB hpath
  have hcross (a b) (hab : a ≠ b) (s t : ℝ≥0) (_ : s ≤ t) :=
    distinct_increment_indepFun hpath a b hab s t
  have hjoint (a b) (_ : a ≠ b) (s t : ℝ≥0) (hst : s ≤ t) :=
    pair_increment_indep_past (fun a => (hB a).toIsPreBrownianReal) mB hpath a b hst
  obtain ⟨M,K,hMa,hKa,hMc,hKc,hinit,hinv,hMres,_,_⟩ := exists_joint_source_matrices B hB mB hpath ν
  have hMI := forward_common_residual B hB ℱ hBa hind ν M hMa hMc hMres
  have hM0 : ∀ᵐ ω ∂P, M 0 ω = 1 := hinit.mono fun _ h => h.1
  have hKM : ∀ᵐ ω ∂P, ∀ t, K t ω * M t ω = 1 := hinv.mono fun _ h t => (h t).2.2.1
  have hx := source_eq_variation B hB ℱ hBa hind hcross hjoint ν μ M K X X₀
    hM0 hX0 hKM hMa hXa hMc hXc hXh hMI hXI
  have hy := source_eq_variation B hB ℱ hBa hind hcross hjoint ν μ M K Y X₀
    hM0 hY0 hKM hMa hYa hMc hYc hYh hMI hYI
  filter_upwards [hx,hy] with ω hxω hyω
  intro t
  exact (hxω t).trans (hyω t).symm

end MatrixBougerol.ReverseVariationSource
