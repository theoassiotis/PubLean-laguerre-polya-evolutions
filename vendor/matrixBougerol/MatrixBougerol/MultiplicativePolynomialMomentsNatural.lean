module

public import MatrixBougerol.MultiplicativePolynomialMoments
public import MatrixBougerol.WNaturalVariationConstructionMatrices

/-! Closed construction of actual source multiplicative matrices, their true
inverse, and every dyadic finite-prefix matrix-norm moment. The only inputs
are the original Brownian model and real drift, with no moment hypotheses. -/

@[expose] public section

open Matrix Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology Matrix.Norms.L2Operator
open LaguerreGeneral.Internal
open MatrixBougerol.FiniteBrownianFiltration MatrixBougerol.JointSourceMatrices
open MatrixBougerol.MatrixItoProduct MatrixBougerol.WNaturalVariationConstructionMatrices

namespace MatrixBougerol.MultiplicativePolynomialMoments

variable {n Ω : Type*} [Fintype n] [DecidableEq n] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- Full source-only matrix/inverse factory with produced polynomial
moments. Its three native canonical equations and exact inverse identities
are retained, so the moments apply to actual matrix SDE solutions. -/
theorem exists_natural_matrices_with_all_polynomial_moments
    (B : (n × n × Bool) → ℝ≥0 → Ω → ℝ)
    (hB : ∀ a, IsBrownianReal (B a) P) (mB : ∀ a t, Measurable (B a t))
    (hpath : iIndepFun (fun a ω t => B a t ω) P) (ν : ℝ) :
    ∃ M K : ℝ≥0 → Ω → Matrix n n ℂ,
    ∃ hMa : StronglyAdapted (naturalFiltration mB) M,
    ∃ hKa : StronglyAdapted (naturalFiltration mB) K,
    ∃ hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω),
    ∃ hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω),
      (∀ᵐ ω ∂P, M 0 ω = 1 ∧ K 0 ω = 1) ∧
      (∀ᵐ ω ∂P, ∀ t, IsUnit (M t ω) ∧ M t ω * K t ω = 1 ∧ K t ω * M t ω = 1 ∧
        K t ω = (M t ω)⁻¹ ∧ (K t ω)ᴴ = ((M t ω)ᴴ)⁻¹) ∧
      (∀ r i j T, (fun ω => matrixEntryCoordinate M r i j T ω - matrixEntryCoordinate M r i j 0 ω -
        ∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate (fun t ω => ν • M t ω) r i j u.toNNReal ω) =ᵐ[P]
        matrixIntegralValue B hB (naturalFiltration mB)
          (stronglyAdapted_coordinate mB) (native_increment_indep B hB mB hpath)
          forwardDiffusion continuous_forwardDiffusion M hMa hMc r i j T) ∧
      (∀ r i j T, (fun ω => matrixEntryCoordinate K r i j T ω - matrixEntryCoordinate K r i j 0 ω -
        ∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate (fun t ω => (-ν) • K t ω) r i j u.toNNReal ω) =ᵐ[P]
        matrixIntegralValue B hB (naturalFiltration mB)
          (stronglyAdapted_coordinate mB) (native_increment_indep B hB mB hpath)
          inverseDiffusion continuous_inverseDiffusion K hKa hKc r i j T) ∧
      (∀ r i j T, (fun ω => matrixEntryCoordinate (fun t ω => (K t ω)ᴴ) r i j T ω -
        matrixEntryCoordinate (fun t ω => (K t ω)ᴴ) r i j 0 ω -
        ∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate (fun t ω => (-ν) • (K t ω)ᴴ) r i j u.toNNReal ω) =ᵐ[P]
        matrixIntegralValue B hB (naturalFiltration mB)
          (stronglyAdapted_coordinate mB) (native_increment_indep B hB mB hpath)
          adjointInverseDiffusion continuous_adjointInverseDiffusion (fun t ω => (K t ω)ᴴ)
          (fun t => continuous_adjoint.comp_stronglyMeasurable (hKa t))
          (hKc.mono fun _ hc => continuous_adjoint.comp hc) r i j T) ∧
      (∀ k T, ∃ C : ℝ≥0, ∀ t, t ≤ T →
        Integrable (fun ω => ‖M t ω‖^(2^(k+1))) P ∧
          (∫ ω, ‖M t ω‖^(2^(k+1)) ∂P) ≤ (C:ℝ)) ∧
      (∀ k T, ∃ C : ℝ≥0, ∀ t, t ≤ T →
        Integrable (fun ω => ‖K t ω‖^(2^(k+1))) P ∧
          (∫ ω, ‖K t ω‖^(2^(k+1)) ∂P) ≤ (C:ℝ)) := by
  obtain ⟨M,K,hMa,hKa,hMc,hKc,hinit,hinv,hMI,hKI,hAI⟩ :=
    exists_W_natural_source_matrices B hB mB hpath ν
  have hcross a b (hab : a ≠ b) s t (_ : s ≤ t) :=
    distinct_increment_indepFun hpath a b hab s t
  have hjoint a b (_ : a ≠ b) s t (hst : s ≤ t) :=
    pair_increment_indep_past (fun a => (hB a).toIsPreBrownianReal) mB hpath a b hst
  refine ⟨M,K,hMa,hKa,hMc,hKc,hinit,hinv,hMI,hKI,hAI,?_,?_⟩
  · intro k
    exact native_forward_uniform_dyadic_moments k B hB (naturalFiltration mB)
      (stronglyAdapted_coordinate mB) (native_increment_indep B hB mB hpath) hcross hjoint
      ν M hMa hMc (hinit.mono fun _ h => h.1) hMI
  · intro k
    exact native_inverse_uniform_dyadic_moments k B hB (naturalFiltration mB)
      (stronglyAdapted_coordinate mB) (native_increment_indep B hB mB hpath) hcross hjoint
      (-ν) K hKa hKc (hinit.mono fun _ h => h.2) hKI

end MatrixBougerol.MultiplicativePolynomialMoments
