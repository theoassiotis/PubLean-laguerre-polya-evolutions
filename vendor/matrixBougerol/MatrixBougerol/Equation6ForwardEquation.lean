module
public import MatrixBougerol.Equation6KernelTestRegularity
public import MatrixBougerol.InvariantLimit
@[expose] public section
open Set Filter MeasureTheory ProbabilityTheory Matrix CauchyMoments
open scoped NNReal ENNReal Topology Matrix.Norms.L2Operator
open LaguerreGeneral.Internal
open MatrixBougerol.Equation6CompactDynkin MatrixBougerol.Equation6TransitionKernel
open MatrixBougerol.Equation6KernelTestRegularity MatrixBougerol.Equation6L2Uniqueness
open MatrixBougerol.FiniteBrownianFiltration MatrixBougerol.MatrixItoProduct
open MatrixBougerol.HuaPickrellInfinitesimalInvariance
namespace MatrixBougerol.Equation6ForwardEquation

lemma integral_bind_bounded {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    (κ : Kernel E E) [IsMarkovKernel κ] (π : Measure E) [IsProbabilityMeasure π]
    (g : E → ℝ) (hg : Continuous g) (D : ℝ) (hb : ∀ y, ‖g y‖ ≤ D) :
    (∫ y, g y ∂π.bind κ) = ∫ x, ∫ y, g y ∂κ x ∂π := by
  have hi : Integrable g ((κ ∘ₖ Kernel.const Unit π) ()) :=
    Integrable.of_bound (μ := ((κ ∘ₖ Kernel.const Unit π) ())) hg.measurable.aestronglyMeasurable D (Eventually.of_forall hb)
  exact Kernel.integral_comp (κ := Kernel.const Unit π) (η := κ) (a := ()) hi

theorem actual_kernel_forward_equation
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
    (f : HermitianMatrix N → ℝ) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (T : ℝ≥0) :
    (∫ y, f y ∂π.bind (κ T)) = (∫ y, f y ∂π) +
      ∫ r in Ioc (0:ℝ) (T:ℝ), ∫ y, noiseGenerator s f y ∂π.bind (κ r.toNNReal) := by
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
    exact (equation6_compact_dynkin B hB ℱ hBa hind
      (fun a b hab u v _ => distinct_increment_indepFun hpath a b hab u v)
      (fun a b _ u v huv => pair_increment_indep_past (fun a => (hB a).toIsPreBrownianReal) mB hpath a b huv)
      s H (U H) (hUa H) (hUc H) (hU0 H) (hXI H) f hf hc T).2.2
  obtain ⟨_hm,htc,D,hD⟩ := generator_kernel_test_regular ℱ X hXa hXc κ hκmap s f hf hc
  let A := fun t H => ∫ y, noiseGenerator s f y ∂κ t H
  have hTime := bounded_process_time_expectation (P := π) A
    (fun t => (hG.measurable.stronglyMeasurable.integral_kernel (κ:=κ t)).aestronglyMeasurable)
    (Eventually.of_forall htc) D (Eventually.of_forall fun H t => hD t H) T
  obtain ⟨Cf,hCf⟩ := hc.exists_bound_of_continuous hf.continuous
  obtain ⟨Cg,hCg⟩ := source_generator_bounded s f hf hc
  have hfi : Integrable f π := Integrable.of_bound hf.continuous.measurable.aestronglyMeasurable Cf (Eventually.of_forall hCf)
  calc
    _ = ∫ H, (∫ y, f y ∂κ T H) ∂π := integral_bind_bounded (κ T) π f hf.continuous Cf hCf
    _ = ∫ H, f H + (∫ r in Ioc (0:ℝ) (T:ℝ), A r.toNNReal H) ∂π :=
      integral_congr_ae (Eventually.of_forall hper)
    _ = (∫ H, f H ∂π) + ∫ H, (∫ r in Ioc (0:ℝ) (T:ℝ), A r.toNNReal H) ∂π :=
      integral_add hfi hTime.1
    _ = (∫ H, f H ∂π) + ∫ r in Ioc (0:ℝ) (T:ℝ), ∫ H, A r.toNNReal H ∂π := by rw [hTime.2]
    _ = _ := by
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r _hr
      exact (integral_bind_bounded (κ r.toNNReal) π (noiseGenerator s f) hG Cg hCg).symm

/-- Actual equation-(6) kernel mixtures solve the intrinsic compact-test
forward equation for EVERY initial probability, without moment assumptions.
No invariance or forward-equation uniqueness is asserted. -/
theorem exists_equation6_forward_kernels
    {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : (Fin N × Fin N × Bool) → ℝ≥0 → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (mB : ∀ a t, Measurable (B a t)) (hpath : iIndepFun (fun a ω t => B a t ω) P)
    (s : ℂ) :
    let ℱ := naturalFiltration mB
    let hBa := stronglyAdapted_coordinate mB
    let hind := fun a u v huv => coordinate_increment_indep_past (s := u) (t := v)
      (fun a => (hB a).toIsPreBrownianReal) mB hpath a huv
    ∃ X : HermitianMatrix N → ℝ≥0 → Ω → Matrix (Fin N) (Fin N) ℂ,
    ∃ hXa : ∀ H, StronglyAdapted ℱ (X H),
    ∃ hXc : ∀ H, ∀ᵐ ω ∂P, Continuous (fun t => X H t ω),
      (∀ H t ω, (X H t ω).IsHermitian) ∧
      (∀ H, X H 0 =ᵐ[P] fun _ => (H : Matrix (Fin N) (Fin N) ℂ)) ∧
      (∀ H r i j T, (fun ω => matrixEntryCoordinate (X H) r i j T ω -
        matrixEntryCoordinate (X H) r i j 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
          matrixEntryCoordinate (fun t ω => SDECoefficients.drift s (X H t ω)) r i j u.toNNReal ω) =ᵐ[P]
        equation6ItoSum hB ℱ hBa hind (X H) (hXa H) (hXc H) r i j T) ∧
      ∃ κ : ℝ≥0 → Kernel (HermitianMatrix N) (HermitianMatrix N),
        (∀ T, IsMarkovKernel (κ T)) ∧
        (∀ T H, κ T H = P.map (fun ω => hermitianProjectionState (X H T ω))) ∧
        (∀ T, Continuous (fun H => hermitianLawAt (P := P) (X H) T)) ∧
        ∀ (π : Measure (HermitianMatrix N)) [IsProbabilityMeasure π]
          (f : HermitianMatrix N → ℝ) (_hf : ContDiff ℝ 2 f) (_hc : HasCompactSupport f) (T : ℝ≥0),
          (∫ y, f y ∂π.bind (κ T)) = (∫ y, f y ∂π) +
            ∫ r in Ioc (0:ℝ) (T:ℝ), ∫ y, noiseGenerator s f y ∂π.bind (κ r.toNNReal) := by
  dsimp only
  obtain ⟨X,hXa,hXc,hXH,hX0,hXI,κ,hκ,hκmap,hcont⟩ :=
    exists_equation6_transition_kernels B hB mB hpath s
  refine ⟨X,hXa,hXc,hXH,hX0,hXI,κ,hκ,hκmap,hcont,?_⟩
  intro π hπ f hf hc T
  exact actual_kernel_forward_equation B hB mB hpath s X hXa hXc hXH hX0 hXI κ hκ hκmap π f hf hc T

end MatrixBougerol.Equation6ForwardEquation
