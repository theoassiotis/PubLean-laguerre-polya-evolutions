module

public import MatrixBougerol.Equation6ForwardEquation
public import MatrixBougerol.Equation6BoundedKernelTestRegularity
public import MatrixBougerol.Equation6WeightedDynkin
public import MatrixBougerol.HuaPickrellStationaryTestExtensionWeighted

/-! Actual equation-(6) forward equations for bounded C² observables with
quadratic-weight derivative decay, from every initial probability. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix CauchyMoments
open scoped NNReal ENNReal Topology Matrix.Norms.L2Operator
open scoped MatrixBougerol.HuaPickrellStationaryTestExtension
open LaguerreGeneral.Internal
open MatrixBougerol.Equation6CompactDynkin MatrixBougerol.Equation6TransitionKernel
open MatrixBougerol.Equation6BoundedDynkin MatrixBougerol.Equation6WeightedDynkin
open MatrixBougerol.Equation6BoundedKernelTestRegularity MatrixBougerol.Equation6L2Uniqueness
open MatrixBougerol.FiniteBrownianFiltration MatrixBougerol.MatrixItoProduct
open MatrixBougerol.HuaPickrellInfinitesimalInvariance
open MatrixBougerol.HuaPickrellStationaryTestExtension MatrixBougerol.Equation6ForwardEquation

namespace MatrixBougerol.Equation6WeightedForwardEquation

/-- Boundedness of the literal source noise generator from the actual weighted
first/second derivative estimates, without a state or initial-law moment. -/
theorem weighted_noise_generator_bounded (s : ℂ) (N : ℕ)
    (f : HermitianMatrix N → ℝ) (hf : ContDiff ℝ 2 f) (C1 C2 : ℝ)
    (hDf : ∀ H, (1+‖H‖)^2*‖fderiv ℝ f H‖ ≤ C1)
    (hDDf : ∀ H, (1+‖H‖)^2*‖fderiv ℝ (fderiv ℝ f) H‖ ≤ C2) :
    ∃ D : ℝ≥0, ∀ H, ‖noiseGenerator s f H‖ ≤ (D : ℝ) := by
  obtain ⟨D,hDn,hD⟩ := weighted_derivative_generator_bounded s N f hf C1 C2 hDf hDDf
  refine ⟨⟨D,hDn⟩,fun H => ?_⟩
  rw [noiseGenerator_eq_generator]
  exact hD H

/-- The actual source kernel mixtures obey Dynkin's forward equation for the
bounded noncompact weighted-derivative class. No moment, semigroup, invariance,
or forward-equation uniqueness assumption is supplied. -/
theorem actual_kernel_weighted_forward_equation
    {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : (Fin N × Fin N × Bool) → ℝ≥0 → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (mB : ∀ a t, Measurable (B a t)) (hpath : iIndepFun (fun a ω t => B a t ω) P)
    (s : ℂ) (X : HermitianMatrix N → ℝ≥0 → Ω → Matrix (Fin N) (Fin N) ℂ)
    (hXa : ∀ H, StronglyAdapted (naturalFiltration mB) (X H))
    (hXc : ∀ H, ∀ᵐ ω ∂P, Continuous (fun t => X H t ω))
    (hXH : ∀ H t ω, (X H t ω).IsHermitian)
    (hX0 : ∀ H, X H 0 =ᵐ[P] fun _ => (H : Matrix (Fin N) (Fin N) ℂ))
    (hXI : ∀ H r i j T, (fun ω => matrixEntryCoordinate (X H) r i j T ω -
      matrixEntryCoordinate (X H) r i j 0 ω - ∫ u in Ioc (0:ℝ) (T:ℝ),
        matrixEntryCoordinate (fun t ω => SDECoefficients.drift s (X H t ω)) r i j u.toNNReal ω) =ᵐ[P]
      equation6ItoSum hB (naturalFiltration mB) (stronglyAdapted_coordinate mB)
        (fun a u v huv => coordinate_increment_indep_past (s:=u) (t:=v)
          (fun a => (hB a).toIsPreBrownianReal) mB hpath a huv)
        (X H) (hXa H) (hXc H) r i j T)
    (κ : ℝ≥0 → Kernel (HermitianMatrix N) (HermitianMatrix N))
    (hκ : ∀ t, IsMarkovKernel (κ t))
    (hκmap : ∀ t H, κ t H = P.map (fun ω => hermitianProjectionState (X H t ω)))
    (π : Measure (HermitianMatrix N)) [IsProbabilityMeasure π]
    (f : HermitianMatrix N → ℝ) (hf : ContDiff ℝ 2 f)
    (A : ℝ≥0) (hA : ∀ H, ‖f H‖ ≤ (A : ℝ)) (C1 C2 : ℝ)
    (hDf : ∀ H, (1+‖H‖)^2*‖fderiv ℝ f H‖ ≤ C1)
    (hDDf : ∀ H, (1+‖H‖)^2*‖fderiv ℝ (fderiv ℝ f) H‖ ≤ C2) (T : ℝ≥0) :
    (∫ y, f y ∂π.bind (κ T)) = (∫ y, f y ∂π) +
      ∫ r in Ioc (0:ℝ) (T:ℝ), ∫ y, noiseGenerator s f y ∂π.bind (κ r.toNNReal) := by
  classical
  obtain ⟨D,hD⟩ := weighted_noise_generator_bounded s N f hf C1 C2 hDf hDDf
  choose C hC using fun i a => transformed_source_coefficient_bounded_of_weighted_derivative f hf C1 hDf i a
  let := hκ
  let ℱ := naturalFiltration mB
  let hBa := stronglyAdapted_coordinate mB
  let hind := fun a u v huv => coordinate_increment_indep_past (s:=u) (t:=v)
    (fun a => (hB a).toIsPreBrownianReal) mB hpath a huv
  let U := fun H t ω => (⟨X H t ω, (hXH H t ω).isSelfAdjoint⟩ : HermitianMatrix N)
  have hUa H : StronglyAdapted ℱ (U H) := fun t => ((hXa H t).measurable.subtype_mk).stronglyMeasurable
  have hUc H : ∀ᵐ ω ∂P, Continuous (fun t => U H t ω) :=
    (hXc H).mono fun _ h => h.subtype_mk _
  have hU0 H : U H 0 =ᵐ[P] fun _ => H := (hX0 H).mono fun _ h => Subtype.ext h
  have hκU t H : κ t H = P.map (U H t) := by
    rw [hκmap]
    congr 1
    funext ω
    apply Subtype.ext
    exact Equation6CoordinateLipschitz.hermitianProjection_eq _ (hXH H t ω)
  have hmap t H (g : HermitianMatrix N → ℝ) (hg : Continuous g) :
      (∫ y, g y ∂κ t H) = ∫ ω, g (U H t ω) ∂P := by
    rw [hκU]
    exact integral_map (((hUa H t).mono (ℱ.le t)).measurable.aemeasurable) hg.measurable.aestronglyMeasurable
  have hG := continuous_noiseGenerator s f hf
  have hper H : (∫ y, f y ∂κ T H) = f H +
      ∫ r in Ioc (0:ℝ) (T:ℝ), ∫ y, noiseGenerator s f y ∂κ r.toNNReal H := by
    rw [hmap T H f hf.continuous]
    simp_rw [hmap _ H (noiseGenerator s f) hG]
    exact (equation6_bounded_dynkin B hB ℱ hBa hind
      (fun a b hab u v _ => distinct_increment_indepFun hpath a b hab u v)
      (fun a b _ u v huv => pair_increment_indep_past (fun a => (hB a).toIsPreBrownianReal) mB hpath a b huv)
      s H (U H) (hUa H) (hUc H) (hU0 H) (hXI H) f hf A hA C hC D hD T).2.2
  obtain ⟨_hm,htc,hDb⟩ := bounded_kernel_test_regular ℱ X hXa hXc κ hκmap (noiseGenerator s f) hG D hD
  let Ftime := fun t H => ∫ y, noiseGenerator s f y ∂κ t H
  have hTime := bounded_process_time_expectation (P := π) Ftime
    (fun t => (hG.measurable.stronglyMeasurable.integral_kernel (κ:=κ t)).aestronglyMeasurable)
    (Eventually.of_forall htc) D (Eventually.of_forall fun H t => hDb t H) T
  have hfi : Integrable f π := Integrable.of_bound hf.continuous.measurable.aestronglyMeasurable A (Eventually.of_forall hA)
  calc
    _ = ∫ H, (∫ y, f y ∂κ T H) ∂π := integral_bind_bounded (κ T) π f hf.continuous A hA
    _ = ∫ H, f H + (∫ r in Ioc (0:ℝ) (T:ℝ), Ftime r.toNNReal H) ∂π :=
      integral_congr_ae (Eventually.of_forall hper)
    _ = (∫ H, f H ∂π) + ∫ H, (∫ r in Ioc (0:ℝ) (T:ℝ), Ftime r.toNNReal H) ∂π :=
      integral_add hfi hTime.1
    _ = (∫ H, f H ∂π) + ∫ r in Ioc (0:ℝ) (T:ℝ), ∫ H, Ftime r.toNNReal H ∂π := by rw [hTime.2]
    _ = _ := by
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r _hr
      exact (integral_bind_bounded (κ r.toNNReal) π (noiseGenerator s f) hG D hD).symm


end MatrixBougerol.Equation6WeightedForwardEquation
