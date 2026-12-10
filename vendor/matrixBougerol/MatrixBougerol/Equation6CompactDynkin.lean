module

public import MatrixBougerol.CompactTestDynkin
public import MatrixBougerol.HuaPickrellInfinitesimalInvarianceNoise

/-! Genuine equation-(6) compact-test Dynkin expectation formula, using
intrinsic compact bounds for its noncompact ambient extension. No ambient
compact support, state moments, or semigroup invariance is assumed. -/

@[expose] public section

open Matrix Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open CauchyMoments LaguerreGeneral.Internal
open MatrixBougerol.Equation6L2Construction MatrixBougerol.Equation6L2Uniqueness
open MatrixBougerol.Equation6CoordinateLipschitz MatrixBougerol.HuaPickrellInfinitesimalInvariance

namespace MatrixBougerol.Equation6CompactDynkin

noncomputable def unflattenLinear (N : ℕ) :
    (Fin (Fintype.card (Fin N × Fin N × Bool)) → ℝ) →L[ℝ] (Fin N × Fin N × Bool → ℝ) :=
  ContinuousLinearMap.pi fun c => ContinuousLinearMap.proj (coordinateEquiv c)

/-- Genuine continuous linear projection of redundant real coordinates
onto the Hermitian state space. It is not injective. -/
noncomputable def projectionCoordinates (N : ℕ) :
    (Fin (Fintype.card (Fin N × Fin N × Bool)) → ℝ) →L[ℝ] HermitianMatrix N :=
  (projection N).comp ((projectedMatrix (n := Fin N)).comp (unflattenLinear N))

lemma projectionCoordinates_flatten {N : ℕ} (H : HermitianMatrix N) :
    projectionCoordinates N (flattenMatrixLinear (H : Matrix (Fin N) (Fin N) ℂ)) = H := by
  change projection N (projectedMatrix (unflatten (flattenMatrixLinear
    (H : Matrix (Fin N) (Fin N) ℂ)))) = H
  rw [projected_flattenMatrix _ H.isHermitian,projection_coe]

noncomputable def extendTest {N : ℕ} (f : HermitianMatrix N → ℝ)
    (z : Fin (Fintype.card (Fin N × Fin N × Bool)) → ℝ) : ℝ := f (projectionCoordinates N z)

lemma contDiff_extendTest {N : ℕ} (f : HermitianMatrix N → ℝ) (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (extendTest f) := hf.comp (projectionCoordinates N).contDiff

/-- Actual first derivative chain rule on Hermitian input; no ambient
compact support of the extension is claimed. -/
lemma vectorPartial_extendTest_flatten {N : ℕ} (f : HermitianMatrix N → ℝ) (hf : ContDiff ℝ 2 f)
    (H : HermitianMatrix N) (i : Fin (Fintype.card (Fin N × Fin N × Bool))) :
    vectorPartial (extendTest f) i (flattenMatrixLinear (H : Matrix (Fin N) (Fin N) ℂ)) =
      fderiv ℝ f H (projectionCoordinates N (Pi.single i 1)) := by
  have h := (hf.differentiable (by norm_num)
    (projectionCoordinates N (flattenMatrixLinear (H : Matrix (Fin N) (Fin N) ℂ)))).hasFDerivAt.comp
    (flattenMatrixLinear (H : Matrix (Fin N) (Fin N) ℂ)) (projectionCoordinates N).hasFDerivAt
  rw [projectionCoordinates_flatten] at h
  exact congrArg (fun L => L (Pi.single i 1)) h.fderiv

/-- Compact support on the intrinsic carrier bounds every actual transformed
source noise coefficient along Hermitian states. It imposes no false compact
support condition on the redundant ambient extension. -/
theorem transformed_source_coefficient_bounded {N : ℕ} (f : HermitianMatrix N → ℝ)
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (i a : Fin (Fintype.card (Fin N × Fin N × Bool))) :
    ∃ C : ℝ≥0, ∀ H : HermitianMatrix N,
      ‖vectorPartial (extendTest f) i (flattenMatrixLinear (H : Matrix (Fin N) (Fin N) ℂ)) *
        flattenedDiffusion (flattenMatrixLinear (H : Matrix (Fin N) (Fin N) ℂ)) i a‖ ≤ (C : ℝ) := by
  let K := projectionCoordinates N (Pi.single i 1)
  have hd : Continuous (fun H : HermitianMatrix N => fderiv ℝ f H K) :=
    (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hσ : Continuous (fun H : HermitianMatrix N =>
      flattenedDiffusion (flattenMatrixLinear (H : Matrix (Fin N) (Fin N) ℂ)) i a) :=
    (lipschitzWith_flattenedDiffusion i a).continuous.comp
      ((flattenMatrixLinear (n := Fin N)).continuous.comp continuous_subtype_val)
  have hs : HasCompactSupport (fun H : HermitianMatrix N => fderiv ℝ f H K *
      flattenedDiffusion (flattenMatrixLinear (H : Matrix (Fin N) (Fin N) ℂ)) i a) :=
    (hc.fderiv_apply ℝ K).mul_right
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous (hd.mul hσ)
  refine ⟨⟨max C 0,le_max_right _ _⟩,fun H => ?_⟩
  rw [vectorPartial_extendTest_flatten f hf H i]
  exact (hC H).trans (le_max_left _ _)

lemma continuous_driftState (s : ℂ) (N : ℕ) : Continuous (driftState (N := N) s) :=
  (projection N).continuous.comp ((SDECoefficients.lipschitzWith_drift s).continuous.comp continuous_subtype_val)

lemma continuous_noiseState (N : ℕ) (a : Fin N × Fin N × Bool) : Continuous (fun H => noiseState H a) :=
  ((SDECoefficients.locallyLipschitz_diffusionDirection (NoiseAlgebra.direction a)).continuous.comp
    continuous_subtype_val).subtype_mk _

lemma continuous_noiseGenerator {N : ℕ} (s : ℂ) (f : HermitianMatrix N → ℝ) (hf : ContDiff ℝ 2 f) :
    Continuous (noiseGenerator s f) := by
  have hd := hf.continuous_fderiv (by norm_num)
  have hdd := (hf.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).continuous_fderiv (by norm_num)
  exact (hd.clm_apply (continuous_driftState s N)).add
    ((continuous_finsetSum _ fun a _ =>
      (hdd.clm_apply (continuous_noiseState N a)).clm_apply (continuous_noiseState N a)).const_mul (1/2:ℝ))

lemma hasCompactSupport_noiseGenerator {N : ℕ} (s : ℂ) (f : HermitianMatrix N → ℝ)
    (hc : HasCompactSupport f) : HasCompactSupport (noiseGenerator s f) := by
  apply hc.mono'
  intro X hx
  by_contra hXf
  have hd : fderiv ℝ f X = 0 := fderiv_of_notMem_tsupport ℝ hXf
  have hdd : fderiv ℝ (fderiv ℝ f) X = 0 :=
    fderiv_of_notMem_tsupport ℝ (fun h => hXf ((tsupport_fderiv_subset ℝ) h))
  exact hx (by simp [noiseGenerator,hd,hdd])

/-- The intrinsic actual source generator is globally bounded for compact
C² tests; no state moment or diffusion-amplitude bound is imposed. -/
theorem source_generator_bounded {N : ℕ} (s : ℂ) (f : HermitianMatrix N → ℝ)
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    ∃ C : ℝ≥0, ∀ H, ‖noiseGenerator s f H‖ ≤ (C : ℝ) := by
  obtain ⟨C,hC⟩ := (hasCompactSupport_noiseGenerator s f hc).exists_bound_of_continuous
    (continuous_noiseGenerator s f hf)
  exact ⟨⟨max C 0,le_max_right _ _⟩,fun H => (hC H).trans (le_max_left _ _)⟩

lemma fderiv_extendTest {N : ℕ} (f : HermitianMatrix N → ℝ) (hf : ContDiff ℝ 2 f)
    (z : Fin (Fintype.card (Fin N × Fin N × Bool)) → ℝ) :
    fderiv ℝ (extendTest f) z = (fderiv ℝ f (projectionCoordinates N z)).comp (projectionCoordinates N) :=
  ((hf.differentiable (by norm_num) (projectionCoordinates N z)).hasFDerivAt.comp z
    (projectionCoordinates N).hasFDerivAt).fderiv

/-- Actual full Hessian chain rule through the linear Hermitian projection. -/
lemma second_fderiv_extendTest {N : ℕ} (f : HermitianMatrix N → ℝ) (hf : ContDiff ℝ 2 f)
    (z v w : Fin (Fintype.card (Fin N × Fin N × Bool)) → ℝ) :
    fderiv ℝ (fderiv ℝ (extendTest f)) z v w =
      fderiv ℝ (fderiv ℝ f) (projectionCoordinates N z)
        (projectionCoordinates N v) (projectionCoordinates N w) := by
  have he : fderiv ℝ (extendTest f) = fun z =>
      (fderiv ℝ f (projectionCoordinates N z)).comp (projectionCoordinates N) :=
    funext (fderiv_extendTest f hf)
  have hd := ((hf.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).differentiable
    (by norm_num) (projectionCoordinates N z)).hasFDerivAt.comp z (projectionCoordinates N).hasFDerivAt
  have h := hd.clm_comp (hasFDerivAt_const (𝕜 := ℝ) (projectionCoordinates N) z)
  simp only [Function.comp_apply] at h
  rw [← he] at h
  have ha := congrArg (fun L => L v w) h.fderiv
  simpa only [_root_.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply,map_zero,
    ContinuousLinearMap.zero_comp,_root_.zero_apply,zero_add] using ha

/-- The literal coordinate generator is the derivative/drift plus full
noise Hessian contraction, with every shared-driver cross term retained. -/
lemma coordinate_generator_eq_differentials {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (b : (ι → ℝ) → ι → ℝ) (σ : (ι → ℝ) → ι → α → ℝ)
    (f : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    CompactTestDynkin.generator b σ f x = fderiv ℝ f x (b x) + (1/2:ℝ)*
      ∑ a, fderiv ℝ (fderiv ℝ f) x (fun i => σ x i a) (fun i => σ x i a) := by
  have hd := finite_vector_linear_expansion (fderiv ℝ f x) (b x)
  have hh a := finite_vector_bilinear_expansion (fderiv ℝ (fderiv ℝ f) x)
    (fun i => σ x i a) (fun i => σ x i a)
  unfold CompactTestDynkin.generator CompactTestDynkin.driftTerm CompactTestDynkin.hessianTerm
    vectorPartial vectorSecondPartial
  rw [hd]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    ring
  · congr 1
    simp_rw [Finset.mul_sum,hh]
    calc
      _ = ∑ i, ∑ a, ∑ j, fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1)*
          (σ x i a*σ x j a) := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ = ∑ a, ∑ i, ∑ j, fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1)*
          (σ x i a*σ x j a) := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring

/-- Exact source-generator identification after the actual first and second
linear-projection chain rules, without an ambient compact-support premise. -/
theorem projected_generator_eq_source {N : ℕ} (s : ℂ) (f : HermitianMatrix N → ℝ)
    (hf : ContDiff ℝ 2 f) (H : HermitianMatrix N) :
    CompactTestDynkin.generator (flattenedDrift (n := Fin N) s) (flattenedDiffusion (n := Fin N)) (extendTest f)
      (flattenMatrixLinear (H : Matrix (Fin N) (Fin N) ℂ)) = noiseGenerator s f H := by
  let x := flattenMatrixLinear (H : Matrix (Fin N) (Fin N) ℂ)
  have hd : flattenedDrift (n := Fin N) s x = flattenMatrixLinear (driftState s H : Matrix (Fin N) (Fin N) ℂ) := by
    funext i
    rw [driftState_coe]
    change flattenedDrift (n := Fin N) s x i =
      MultiplicativeCoordinates.coordinatesOfMatrix (SDECoefficients.drift s H) (coordinateEquiv.symm i)
    exact flattenedDrift_eq_source s (H : Matrix (Fin N) (Fin N) ℂ) H.isHermitian i
  have hσ a : (fun i => flattenedDiffusion (n := Fin N) x i a) =
      flattenMatrixLinear (noiseState H (coordinateEquiv.symm a) : Matrix (Fin N) (Fin N) ℂ) := by
    funext i
    exact flattenedDiffusion_eq_source (H : Matrix (Fin N) (Fin N) ℂ) H.isHermitian i a
  rw [coordinate_generator_eq_differentials,fderiv_extendTest f hf]
  change fderiv ℝ f (projectionCoordinates N x) (projectionCoordinates N (flattenedDrift s x)) + _ = _
  rw [projectionCoordinates_flatten,hd,projectionCoordinates_flatten]
  dsimp only [x] at hσ ⊢
  simp only [second_fderiv_extendTest f hf,projectionCoordinates_flatten,hσ]
  unfold noiseGenerator
  rw [← (coordinateEquiv (n := Fin N)).sum_comp]
  simp only [Equiv.symm_apply_apply]

/-- Actual ordinary drift-integral regrouping, valid without compact support. -/
lemma itoDriftIntegral_eq_generator {Ω ι α : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] [Fintype α] {P : Measure Ω}
    (b : (ι → ℝ) → ι → ℝ) (hb : ∀ i, Continuous (fun x => b x i))
    (σ : (ι → ℝ) → ι → α → ℝ) (hσ : ∀ i a, Continuous (fun x => σ x i a))
    (f : (ι → ℝ) → ℝ) (hf : ContDiff ℝ 2 f)
    (X : ℝ≥0 → Ω → ι → ℝ) (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (T : ℝ≥0) :
    GeneralVectorDynkin.itoDriftIntegral f X (fun t ω i => b (X t ω) i)
      (fun i a t ω => σ (X t ω) i a) T =ᵐ[P]
      (fun ω => ∫ r in Ioc (0:ℝ) (T:ℝ), CompactTestDynkin.generator b σ f (X r.toNNReal ω)) := by
  filter_upwards [hXc] with ω hx
  have hd i : IntegrableOn (fun r : ℝ => CompactTestDynkin.driftTerm b f i (X r.toNNReal ω)) (Ioc 0 (T:ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      (((CompactTestDynkin.continuous_driftTerm b hb f hf i).comp (hx.comp continuous_real_toNNReal)).intervalIntegrable 0 T)
  have hh i j : IntegrableOn (fun r : ℝ => CompactTestDynkin.hessianTerm σ f i j (X r.toNNReal ω)) (Ioc 0 (T:ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      (((CompactTestDynkin.continuous_hessianTerm σ hσ f hf i j).comp (hx.comp continuous_real_toNNReal)).intervalIntegrable 0 T)
  dsimp only [CompactTestDynkin.driftTerm] at hd
  dsimp only [CompactTestDynkin.hessianTerm] at hh
  dsimp only [GeneralVectorDynkin.itoDriftIntegral,CompactTestDynkin.generator,
    CompactTestDynkin.driftTerm,CompactTestDynkin.hessianTerm]
  rw [integral_add (integrable_finsetSum _ fun i _ => hd i)
    ((integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hh i j).const_mul _),
    integral_const_mul,integral_finsetSum _ fun i _ => hd i]
  congr 1
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hh i j]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact (integral_finsetSum _ fun j _ => hh i j).symm

/-- Genuine equation-(6) Dynkin expectation formula for intrinsic compact C²
tests. All bounds are proved on Hermitian states; the ambient test extension
is never assumed compact. No state moment or generator bound is supplied. -/
theorem equation6_compact_dynkin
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
    (f : HermitianMatrix N → ℝ) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (T : ℝ≥0) :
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
  choose C hC using transformed_source_coefficient_bounded f hf hc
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
  obtain ⟨D,hD⟩ := source_generator_bounded s f hf hc
  have hTime := bounded_process_time_expectation G
    (fun t => ((hGa t).mono (ℱ.le t)).aestronglyMeasurable) hGc D
    (Eventually.of_forall fun ω t => hD (U t ω)) T
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuous hf.continuous
  have hInt t : Integrable (fun ω => f (U t ω)) P :=
    (integrable_const (max A 0)).mono'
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

end MatrixBougerol.Equation6CompactDynkin
