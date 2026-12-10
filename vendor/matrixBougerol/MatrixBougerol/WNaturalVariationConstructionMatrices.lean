module

public import MatrixBougerol.JointSourceMatrices
public import MatrixBougerol.NaturalFiltrationItoTransfer

/-! Actual forward/inverse/adjoint matrix equations constructed in the
multiplicative driver's own natural filtration. No solution is supplied. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal
open MatrixBougerol.MultiplicativeCoordinates MatrixBougerol.MultiplicativeInverseCoordinates
open MatrixBougerol.MultiplicativeAdjointDynamics MatrixBougerol.FiniteBrownianFiltration
open MatrixBougerol.MatrixItoProduct MatrixBougerol.JointSourceMatrices
open MatrixBougerol.NaturalFiltrationItoTransfer

namespace MatrixBougerol.WNaturalVariationConstructionMatrices

variable {Ω n : Type*} [Fintype n] [DecidableEq n] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]

theorem native_increment_indep
    (B : (n × n × Bool) → ℝ≥0 → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (mB : ∀ a t, Measurable (B a t)) (hpath : iIndepFun (fun a ω t => B a t ω) P)
    (a : n × n × Bool) (s t : ℝ≥0) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω => B a t ω-B a s ω) inferInstance)
      (naturalFiltration mB s) P :=
  coordinate_increment_indep_past (fun a => (hB a).toIsPreBrownianReal) mB hpath a hst

theorem exists_W_natural_source_matrices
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
          (hKc.mono fun _ hc => continuous_adjoint.comp hc) r i j T) := by
  let W := B
  let ℱ := naturalFiltration mB
  have hW (a) := hB a
  have hWa : ∀ a, StronglyAdapted ℱ (W a) := stronglyAdapted_coordinate mB
  have hWi : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => W a t ω - W a s ω) inferInstance) (ℱ s) P :=
    native_increment_indep B hB mB hpath
  obtain ⟨Z, hZa, hZc, hZ0, hZI, hinv⟩ :=
    NaturalMultiplicativeProcess.exists_natural_multiplicative_solution B hB mB hpath ν
  let ZM := fun t ω => Z t ω true
  let ZK := fun t ω => Z t ω false
  have hZMa : StronglyAdapted ℱ ZM := fun t => (continuous_apply true).comp_stronglyMeasurable (hZa t)
  have hZKa : StronglyAdapted ℱ ZK := fun t => (continuous_apply false).comp_stronglyMeasurable (hZa t)
  have hZMc : ∀ᵐ ω ∂P, Continuous (fun t => ZM t ω) := hZc.mono fun _ hc => (continuous_apply true).comp hc
  have hZKc : ∀ᵐ ω ∂P, Continuous (fun t => ZK t ω) := hZc.mono fun _ hc => (continuous_apply false).comp hc
  have hMI c T := hZI true c T
  have hKI c T : (fun ω => ZK T ω c - ZK 0 ω c -
      ∫ u in Ioc (0 : ℝ) (T : ℝ), driftCoordinates (-ν) (ZK u.toNNReal ω) c) =ᵐ[P]
      fun ω => ∑ a, continuousLocalIto (hW a) ℱ (hWa a) (hWi a)
        (fun t ω => inverseDiffusionCoordinates a (ZK t ω) c)
        (fun t => ((continuous_apply c).comp (lipschitzWith_inverseDiffusionCoordinates a).continuous).comp_stronglyMeasurable (hZKa t))
        (hZKc.mono fun _ hc => ((continuous_apply c).comp (lipschitzWith_inverseDiffusionCoordinates a).continuous).comp hc) T ω := by
    simpa only [jointDriftCoordinates, jointDiffusionCoordinates, Bool.false_eq_true, ↓reduceIte] using hZI false c T
  have hAI := inverse_adjoint_dynamics W hW ℱ hWa hWi ν ZK hZKa hZKc hKI
  let M := fun t ω => matrixOfCoordinates (ZM t ω)
  let K := fun t ω => matrixOfCoordinates (ZK t ω)
  have hMa : StronglyAdapted ℱ M := fun t => continuous_matrixOfCoordinates.comp_stronglyMeasurable (hZMa t)
  have hKa : StronglyAdapted ℱ K := fun t => continuous_matrixOfCoordinates.comp_stronglyMeasurable (hZKa t)
  have hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω) := hZMc.mono fun _ hc => continuous_matrixOfCoordinates.comp hc
  have hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω) := hZKc.mono fun _ hc => continuous_matrixOfCoordinates.comp hc
  refine ⟨M, K, hMa, hKa, hMc, hKc, ?_, ?_, ?_, ?_, ?_⟩
  · exact hZ0.mono fun _ h => ⟨h true, h false⟩
  · filter_upwards [hinv] with ω hω t
    have hm := (hω t).1
    have hk := (hω t).2.1
    change IsUnit (M t ω) at hm
    change K t ω = (M t ω)⁻¹ at hk
    have hd := (Matrix.isUnit_iff_isUnit_det _).mp hm
    exact ⟨hm, by rw [hk]; exact Matrix.mul_nonsing_inv _ hd,
      by rw [hk]; exact Matrix.nonsing_inv_mul _ hd, hk,
      NaturalMultiplicativeProcess.inverse_conjTranspose _ _ hk⟩
  · apply matrix_residual_of_coordinates W hW ℱ hWa hWi forwardDiffusion continuous_forwardDiffusion
      diffusionCoordinates (fun a c => (lipschitzWith_diffusionCoordinate a c).continuous)
      matrixOfCoordinates_diffusion ν ZM hZMa hZMc
    intro c T
    simpa only [jointDriftCoordinates, jointDiffusionCoordinates, ↓reduceIte] using hMI c T
  · exact matrix_residual_of_coordinates W hW ℱ hWa hWi inverseDiffusion continuous_inverseDiffusion
      inverseDiffusionCoordinates (fun a c => (continuous_apply c).comp (lipschitzWith_inverseDiffusionCoordinates a).continuous)
      matrixOfCoordinates_inverseDiffusion (-ν) ZK hZKa hZKc hKI
  · have ha : StronglyAdapted ℱ (fun t ω => adjointCoordinates (ZK t ω)) :=
      fun t => continuous_adjointCoordinates.comp_stronglyMeasurable (hZKa t)
    have hc : ∀ᵐ ω ∂P, Continuous (fun t => adjointCoordinates (ZK t ω)) :=
      hZKc.mono fun _ h => continuous_adjointCoordinates.comp h
    have hr := matrix_residual_of_coordinates W hW ℱ hWa hWi adjointInverseDiffusion continuous_adjointInverseDiffusion
      adjointInverseDiffusionCoordinates (fun a c => (continuous_apply c).comp (continuous_adjointInverseDiffusionCoordinates a))
      matrixOfCoordinates_adjointInverseDiffusion (-ν) (fun t ω => adjointCoordinates (ZK t ω)) ha hc hAI
    intro r i j T
    have hs : (fun t ω => matrixOfCoordinates (adjointCoordinates (ZK t ω))) =
        (fun t ω => (K t ω)ᴴ) := by
      funext t ω
      exact matrixOfCoordinates_adjoint _
    have hv := matrixIntegralValue_congr_process W hW ℱ hWa hWi adjointInverseDiffusion
      continuous_adjointInverseDiffusion _ _
      (fun t => continuous_matrixOfCoordinates.comp_stronglyMeasurable (ha t))
      (fun t => continuous_adjoint.comp_stronglyMeasurable (hKa t))
      (hc.mono fun _ h => continuous_matrixOfCoordinates.comp h)
      (hKc.mono fun _ h => continuous_adjoint.comp h) hs r i j
    apply EventuallyEq.trans (show _ =ᵐ[P]
      matrixIntegralValue W hW ℱ hWa hWi adjointInverseDiffusion continuous_adjointInverseDiffusion
        (fun t ω => matrixOfCoordinates (adjointCoordinates (ZK t ω)))
        (fun t => continuous_matrixOfCoordinates.comp_stronglyMeasurable (ha t))
        (hc.mono fun _ h => continuous_matrixOfCoordinates.comp h) r i j T from ?_)
      (Eventually.of_forall fun ω => congrFun (congrFun hv T) ω)
    simpa only [matrixOfCoordinates_adjoint] using hr r i j T


end MatrixBougerol.WNaturalVariationConstructionMatrices
