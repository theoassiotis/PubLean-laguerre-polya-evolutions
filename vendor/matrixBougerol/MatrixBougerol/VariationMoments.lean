module

public import MatrixBougerol.UnsquaredL2Construction
public import MatrixBougerol.ReverseVariationSource

/-! Produced L² moments for genuine unsquared solutions and for the literal
variation candidate. The proof identifies them with an independently
constructed L² solution before transferring any integrability property. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology Matrix.Norms.L2Operator
open LaguerreGeneral.Internal
open MatrixBougerol.UnsquaredL2Construction MatrixBougerol.ReverseVariationSource
open MatrixBougerol.ReverseVariationClassification MatrixBougerol.VariationSDEConstruction
open MatrixBougerol.FiniteBrownianFiltration MatrixBougerol.JointSourceMatrices
open MatrixBougerol.VariationRegularity MatrixBougerol.VariationCoefficients
open MatrixBougerol.VariationIto MatrixBougerol.VariationProcess
open MatrixBougerol.MatrixItoProduct MatrixBougerol.MatrixProcessItoProduct

namespace MatrixBougerol.VariationMoments

variable {Ω n : Type*} {mΩ : MeasurableSpace Ω} [Fintype n] [DecidableEq n]
  {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- Indistinguishability transfers pointwise L² and the full finite-prefix
expected moment bound. This is an ordinary AE transfer, not an estimate premise. -/
lemma uniformL2_of_indistinguishable
    (X Y : ℝ≥0 → Ω → Matrix n n ℂ) (he : ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω)
    (hY2 : ∀ t, MemLp (Y t) 2 P)
    (hYcap : ∀ T, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, t ≤ T → (∫ ω, ‖Y t ω‖ ^ 2 ∂P) ≤ C) :
    (∀ t, MemLp (X t) 2 P) ∧
      ∀ T, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, t ≤ T → (∫ ω, ‖X t ω‖ ^ 2 ∂P) ≤ C := by
  refine ⟨fun t => (hY2 t).ae_eq (he.mono fun _ h => (h t).symm), ?_⟩
  intro T
  obtain ⟨C, hC, hc⟩ := hYcap T
  refine ⟨C, hC, ?_⟩
  intro t ht
  have hi : (∫ ω, ‖X t ω‖ ^ 2 ∂P) = ∫ ω, ‖Y t ω‖ ^ 2 ∂P :=
    integral_congr_ae (he.mono fun _ h => congrArg (fun A : Matrix n n ℂ => ‖A‖ ^ 2) (h t))
  exact hi.trans_le (hc t ht)

/-- Every actual continuous adapted Hermitian unsquared-source solution has
the L² moments of the independently constructed nice solution. No moment
condition is imposed on the candidate. -/
theorem unsquared_solution_uniformL2
    (B : (Bool × (n × n × Bool)) → ℝ≥0 → Ω → ℝ)
    (hB : ∀ a, IsBrownianReal (B a) P) (mB : ∀ a t, Measurable (B a t))
    (hpath : iIndepFun (fun a ω t => B a t ω) P)
    (ν μ : ℝ) (X₀ : Matrix n n ℂ) (hX₀ : X₀.IsHermitian)
    (X : ℝ≥0 → Ω → Matrix n n ℂ)
    (hXa : StronglyAdapted (naturalFiltration mB) X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hXh : ∀ᵐ ω ∂P, ∀ t, (X t ω).IsHermitian)
    (hX0 : ∀ᵐ ω ∂P, X 0 ω = X₀)
    (hXI : ∀ r i k T, (fun ω => matrixEntryCoordinate X r i k T ω -
      matrixEntryCoordinate X r i k 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate (fun t ω => sourceDrift ν μ (X t ω)) r i k u.toNNReal ω) =ᵐ[P]
      coordinateItoSum hB (naturalFiltration mB) (stronglyAdapted_coordinate mB)
        (driver_increment_indep_past B hB mB hpath)
        (fun q t ω => sourceDiffusion (X t ω) q)
        (fun q t => (continuous_sourceDiffusion q).comp_stronglyMeasurable (hXa t))
        (fun q => hXc.mono fun _ hc => (continuous_sourceDiffusion q).comp hc) r i k T) :
    (∀ t, MemLp (X t) 2 P) ∧
      ∀ T, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, t ≤ T → (∫ ω, ‖X t ω‖ ^ 2 ∂P) ≤ C := by
  obtain ⟨Y, hYa, hYc, hY2, hY0, hYcap, hYh, hYI⟩ :=
    exists_unsquared_L2_solution B hB mB hpath ν μ X₀ hX₀
  have hYr r i k T := hYI.mono fun ω h => by
    have he := h T r i k
    exact (sub_eq_iff_eq_add.mpr (he.trans (add_comm _ _)))
  have he := unsquared_source_pathwise_unique B hB mB hpath ν μ X₀ X Y
    hXa hYa hXc hYc hXh (Eventually.of_forall fun ω t => hYh t ω)
    hX0 hY0 hXI hYr
  exact uniformL2_of_indistinguishable X Y he hY2 hYcap

/-- The literal variation candidate for the supplied multiplicative process
has actual finite-prefix L² moments. The supplied M/K data are genuine source
SDE/initial/inverse outputs; no SDE or moment premise for the candidate occurs. -/
theorem variation_uniformL2
    (B : (Bool × (n × n × Bool)) → ℝ≥0 → Ω → ℝ)
    (hB : ∀ a, IsBrownianReal (B a) P) (mB : ∀ a t, Measurable (B a t))
    (hpath : iIndepFun (fun a ω t => B a t ω) P)
    (ν μ : ℝ) (X₀ : Matrix n n ℂ) (hX₀ : X₀.IsHermitian)
    (M K : ℝ≥0 → Ω → Matrix n n ℂ)
    (hMa : StronglyAdapted (naturalFiltration mB) M)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hM0 : ∀ᵐ ω ∂P, M 0 ω = 1)
    (hKM : ∀ᵐ ω ∂P, ∀ t, K t ω * M t ω = 1)
    (hMres : ∀ r i k T, (fun ω => matrixEntryCoordinate M r i k T ω -
      matrixEntryCoordinate M r i k 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate (fun t ω => ν • M t ω) r i k u.toNNReal ω) =ᵐ[P]
      matrixIntegralValue (fun a => B (true,a)) (fun a => hB (true,a)) (naturalFiltration mB)
        (fun a => stronglyAdapted_coordinate mB (true,a))
        (fun a => driver_increment_indep_past B hB mB hpath (true,a))
        forwardDiffusion continuous_forwardDiffusion M hMa hMc r i k T) :
    let V := variationProcess (fun a => hB (false,a)) (naturalFiltration mB)
      (fun a => stronglyAdapted_coordinate mB (false,a))
      (fun a => driver_increment_indep_past B hB mB hpath (false,a)) M μ hMa hMc X₀ K
    (∀ t, MemLp (V t) 2 P) ∧
      ∀ T, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, t ≤ T → (∫ ω, ‖V t ω‖ ^ 2 ∂P) ≤ C := by
  dsimp only
  let ℱ := naturalFiltration mB
  let hBa := stronglyAdapted_coordinate mB
  let hind := driver_increment_indep_past B hB mB hpath
  obtain ⟨Y, hYa, hYc, hY2, hY0, hYcap, hYh, hYI⟩ :=
    exists_unsquared_L2_solution B hB mB hpath ν μ X₀ hX₀
  have hYr r i k T := hYI.mono fun ω h => by
    have he := h T r i k
    exact (sub_eq_iff_eq_add.mpr (he.trans (add_comm _ _)))
  have hMI := forward_common_residual B hB ℱ hBa hind ν M hMa hMc hMres
  have hcross (a b) (hab : a ≠ b) (s t : ℝ≥0) (_ : s ≤ t) :=
    distinct_increment_indepFun hpath a b hab s t
  have hjoint (a b) (_ : a ≠ b) (s t : ℝ≥0) (hst : s ≤ t) :=
    pair_increment_indep_past (fun a => (hB a).toIsPreBrownianReal) mB hpath a b hst
  have he := source_eq_variation B hB ℱ hBa hind hcross hjoint ν μ M K Y X₀
    hM0 hY0 hKM hMa hYa hMc hYc (Eventually.of_forall fun ω t => hYh t ω) hMI hYr
  exact uniformL2_of_indistinguishable _ Y (he.mono fun _ h t => (h t).symm) hY2 hYcap

end MatrixBougerol.VariationMoments
