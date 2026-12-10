module

public import MatrixBougerol.Equation6CompactDynkin

/-! Noncompact Dynkin tests for the actual equation-(6) SDE. The literal
observable, transformed-noise and generator bounds are analytic test-class
hypotheses, not stationarity or forward-equation uniqueness assumptions. -/

@[expose] public section

open Matrix Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open CauchyMoments LaguerreGeneral.Internal
open MatrixBougerol.Equation6L2Construction MatrixBougerol.Equation6L2Uniqueness
open MatrixBougerol.Equation6CoordinateLipschitz MatrixBougerol.HuaPickrellInfinitesimalInvariance
open MatrixBougerol.Equation6CompactDynkin

namespace MatrixBougerol.Equation6BoundedDynkin

/-- Actual Dynkin identity for bounded C² observables with bounded generator
and bounded derivative-weighted source coefficients. No initial/state moments. -/
theorem equation6_bounded_dynkin
    {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : (Fin N × Fin N × Bool) → ℝ≥0 → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → ProbabilityTheory.Indep
      (MeasurableSpace.comap (fun ω => B a t ω-B a s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ a c, a ≠ c → ∀ s t, s ≤ t →
      ProbabilityTheory.IndepFun (fun ω => B a t ω-B a s ω) (fun ω => B c t ω-B c s ω) P)
    (hjoint : ∀ a c, a ≠ c → ∀ s t, s ≤ t → ProbabilityTheory.Indep (MeasurableSpace.comap
      (fun ω => (B a t ω-B a s ω,B c t ω-B c s ω)) inferInstance) (ℱ s) P)
    (s : ℂ) (H₀ : HermitianMatrix N) (U : ℝ≥0 → Ω → HermitianMatrix N)
    (hUa : StronglyAdapted ℱ U) (hUc : ∀ᵐ ω ∂P, Continuous (fun t => U t ω))
    (hU0 : U 0 =ᵐ[P] fun _ => H₀)
    (hUI : ∀ r i j T, (fun ω => MatrixItoProduct.matrixEntryCoordinate
      (fun t ω => (U t ω : Matrix (Fin N) (Fin N) ℂ)) r i j T ω -
      MatrixItoProduct.matrixEntryCoordinate (fun t ω => (U t ω : Matrix (Fin N) (Fin N) ℂ)) r i j 0 ω -
      ∫ u in Ioc (0:ℝ) (T:ℝ), MatrixItoProduct.matrixEntryCoordinate
        (fun t ω => SDECoefficients.drift s (U t ω)) r i j u.toNNReal ω) =ᵐ[P]
      equation6ItoSum hB ℱ hBa hind (fun t ω => (U t ω : Matrix (Fin N) (Fin N) ℂ))
        (fun t => (HermitianDeterminantPhase.inclusion N).continuous.comp_stronglyMeasurable (hUa t))
        (hUc.mono fun _ hc => (HermitianDeterminantPhase.inclusion N).continuous.comp hc) r i j T)
    (f : HermitianMatrix N → ℝ) (hf : ContDiff ℝ 2 f)
    (A : ℝ≥0) (hA : ∀ H, ‖f H‖ ≤ (A : ℝ))
    (C : Fin (Fintype.card (Fin N × Fin N × Bool)) →
      Fin (Fintype.card (Fin N × Fin N × Bool)) → ℝ≥0)
    (hC : ∀ i a (H : HermitianMatrix N),
      ‖vectorPartial (extendTest f) i (flattenMatrixLinear (H : Matrix (Fin N) (Fin N) ℂ)) *
        flattenedDiffusion (flattenMatrixLinear (H : Matrix (Fin N) (Fin N) ℂ)) i a‖ ≤ (C i a : ℝ))
    (D : ℝ≥0) (hD : ∀ H, ‖noiseGenerator s f H‖ ≤ (D : ℝ)) (T : ℝ≥0) :
    Integrable (fun ω => f (U T ω)) P ∧
    Integrable (fun ω => ∫ r in Ioc (0:ℝ) (T:ℝ), noiseGenerator s f (U r.toNNReal ω)) P ∧
      (∫ ω, f (U T ω) ∂P) = f H₀+
        ∫ r in Ioc (0:ℝ) (T:ℝ), (∫ ω, noiseGenerator s f (U r.toNNReal ω) ∂P) := by
  classical
  let X := fun t ω => (U t ω : Matrix (Fin N) (Fin N) ℂ)
  have hXa : StronglyAdapted ℱ X := fun t =>
    (HermitianDeterminantPhase.inclusion N).continuous.comp_stronglyMeasurable (hUa t)
  have hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) := hUc.mono fun _ hc =>
    (HermitianDeterminantPhase.inclusion N).continuous.comp hc
  have hX0 : X 0 =ᵐ[P] fun _ => (H₀ : Matrix (Fin N) (Fin N) ℂ) :=
    hU0.mono fun _ h => congrArg Subtype.val h
  let F := fun t ω => flattenMatrixLinear (X t ω)
  have hFa : StronglyAdapted ℱ F := fun t => (flattenMatrixLinear (n := Fin N)).continuous.comp_stronglyMeasurable (hXa t)
  have hFc : ∀ᵐ ω ∂P, Continuous (fun t => F t ω) := hXc.mono fun _ hx =>
    (flattenMatrixLinear (n := Fin N)).continuous.comp hx
  have hFeq := source_residual_to_flattened hB ℱ hBa hind s H₀ X hXa hXc
    (Eventually.of_forall fun ω t => (U t ω).isHermitian) hX0 hUI
  let b := flattenedDrift (n := Fin N) s
  let σ := flattenedDiffusion (n := Fin N)
  let a := fun t ω i => b (F t ω) i
  let K := fun i u t ω => σ (F t ω) i u
  have ha i : ∀ᵐ ω ∂P, ∀ p q, IntervalIntegrable (fun r : ℝ => a r.toNNReal ω i) volume p q :=
    hFc.mono fun _ hx p q => ((lipschitzWith_flattenedDrift s i).continuous.comp
      (hx.comp continuous_real_toNNReal)).intervalIntegrable p q
  have hKa i u : StronglyAdapted ℱ (K i u) := fun t =>
    (lipschitzWith_flattenedDiffusion i u).continuous.comp_stronglyMeasurable (hFa t)
  have hKc i u : ∀ᵐ ω ∂P, Continuous (fun t => K i u t ω) := hFc.mono fun _ hx =>
    (lipschitzWith_flattenedDiffusion i u).continuous.comp hx
  have hFR i S : (fun ω => F S ω i-F 0 ω i-∫r in Ioc (0:ℝ) (S:ℝ), a r.toNNReal ω i) =ᵐ[P]
      (fun ω => ∑u, continuousLocalIto (hB (coordinateEquiv.symm u)) ℱ (hBa (coordinateEquiv.symm u))
        (hind (coordinateEquiv.symm u)) (K i u) (hKa i u) (hKc i u) S ω) := by
    filter_upwards [hFeq i S,hU0] with ω h h0
    have hz : F 0 ω i = flattenMatrixLinear (H₀ : Matrix (Fin N) (Fin N) ℂ) i :=
      congrArg (fun H : HermitianMatrix N => flattenMatrixLinear (H : Matrix (Fin N) (Fin N) ℂ) i) h0
    change F S ω i = _ at h
    linarith only [h,hz]
  have hRes := GeneralVectorDynkin.vector_dynkin_residual_of_bound
    (fun u => B (coordinateEquiv.symm u)) (fun u => hB (coordinateEquiv.symm u)) ℱ
    (fun u => hBa (coordinateEquiv.symm u)) (fun u => hind (coordinateEquiv.symm u))
    (fun u v huv p q hpq => hcross _ _ ((coordinateEquiv (n := Fin N)).symm.injective.ne huv) p q hpq)
    (fun u v huv p q hpq => hjoint _ _ ((coordinateEquiv (n := Fin N)).symm.injective.ne huv) p q hpq)
    F a K hFa hFc ha hKa hKc hFR (extendTest f) (contDiff_extendTest f hf) C
    (fun i u => Eventually.of_forall fun ω t => hC i u (U t ω)) T
  have hReg := itoDriftIntegral_eq_generator b (fun i => (lipschitzWith_flattenedDrift s i).continuous)
    σ (fun i u => (lipschitzWith_flattenedDiffusion i u).continuous) (extendTest f)
    (contDiff_extendTest f hf) F hFc T
  let G := fun t ω => noiseGenerator s f (U t ω)
  have hIto : GeneralVectorDynkin.itoDriftIntegral (extendTest f) F a K T =ᵐ[P]
      (fun ω => ∫r in Ioc (0:ℝ) (T:ℝ), G r.toNNReal ω) := by
    filter_upwards [hReg] with ω h
    exact h.trans (integral_congr_ae (Eventually.of_forall fun r =>
      projected_generator_eq_source s f hf (U r.toNNReal ω)))
  have hGc : ∀ᵐ ω ∂P, Continuous (fun t => G t ω) := hUc.mono fun _ hu =>
    (continuous_noiseGenerator s f hf).comp hu
  have hGa : StronglyAdapted ℱ G := fun t =>
    (continuous_noiseGenerator s f hf).comp_stronglyMeasurable (hUa t)
  have hTime := bounded_process_time_expectation G
    (fun t => ((hGa t).mono (ℱ.le t)).aestronglyMeasurable) hGc D
    (Eventually.of_forall fun ω t => hD (U t ω)) T
  have hInt t : Integrable (fun ω => f (U t ω)) P :=
    (integrable_const (max (A : ℝ) 0)).mono'
      (hf.continuous.comp_stronglyMeasurable ((hUa t).mono (ℱ.le t))).aestronglyMeasurable
      (Eventually.of_forall fun ω => (hA _).trans (le_max_left _ _))
  have hDriftInt := hTime.1.congr hIto.symm
  have hfx t ω : extendTest f (F t ω) = f (U t ω) := congrArg f (projectionCoordinates_flatten (U t ω))
  have hm := hRes.2
  simp_rw [hfx] at hm
  have hsub : (∫ω, f (U T ω)-f (U 0 ω) ∂P) = (∫ω, f (U T ω) ∂P)-(∫ω, f (U 0 ω) ∂P) :=
    integral_sub (hInt T) (hInt 0)
  have hsub2 : (∫ω, f (U T ω)-f (U 0 ω)-GeneralVectorDynkin.itoDriftIntegral (extendTest f) F a K T ω ∂P) =
      (∫ω, f (U T ω)-f (U 0 ω) ∂P)-(∫ω, GeneralVectorDynkin.itoDriftIntegral (extendTest f) F a K T ω ∂P) := by
    simpa only [Pi.sub_apply] using integral_sub ((hInt T).sub (hInt 0)) hDriftInt
  have h0 : (∫ω, f (U 0 ω) ∂P) = f H₀ := by
    rw [integral_congr_ae (hU0.mono fun _ h => congrArg f h)]
    simp
  rw [hsub2,hsub,h0] at hm
  have hdm := (integral_congr_ae hIto).trans hTime.2
  exact ⟨hInt T,hTime.1,by linarith only [hm,hdm]⟩

end MatrixBougerol.Equation6BoundedDynkin
