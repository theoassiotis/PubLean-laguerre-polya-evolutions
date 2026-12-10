module

public import MatrixBougerol.UnsquaredCoordinateLipschitz
public import MatrixBougerol.Equation6L2Construction
public import MatrixBougerol.VariationIto

/-! Closed L² construction of the literal unsquared source equation. Neither
multiplicative inverse processes nor moment estimates are input premises. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory Matrix.Norms.L2Operator
open LaguerreGeneral.Internal
open MatrixBougerol.MultiplicativeCoordinates
open MatrixBougerol.UnsquaredCoordinateLipschitz
open MatrixBougerol.Equation6L2Construction
open MatrixBougerol.Equation6CoordinateLipschitz
  (projectedMatrix projectedMatrix_eq_of_isHermitian hermitianProjection hermitianProjection_eq
    hermitianProjection_isHermitian)
open MatrixBougerol.VariationRegularity MatrixBougerol.VariationCoefficients
open MatrixBougerol.VariationIto MatrixBougerol.MatrixItoProduct
open MatrixBougerol.MatrixProcessItoProduct MatrixBougerol.FiniteBrownianFiltration
open MatrixBougerol.HermitianForcingIntegral

namespace MatrixBougerol.UnsquaredL2Construction

variable {n Ω : Type*} [Fintype n] [DecidableEq n]

noncomputable def noiseEquiv : Bool × (n × n × Bool) ≃
    Fin (Fintype.card (Bool × (n × n × Bool))) := Fintype.equivFin _

noncomputable def flattenedDrift (ν μ : ℝ) (z : Fin (Fintype.card (n × n × Bool)) → ℝ)
    (i : Fin (Fintype.card (n × n × Bool))) : ℝ := drift ν μ (unflatten z) (coordinateEquiv.symm i)

noncomputable def flattenedDiffusion (z : Fin (Fintype.card (n × n × Bool)) → ℝ)
    (i : Fin (Fintype.card (n × n × Bool))) (a : Fin (Fintype.card (Bool × (n × n × Bool)))) : ℝ :=
  diffusion (unflatten z) (coordinateEquiv.symm i) (noiseEquiv.symm a)

lemma lipschitzWith_flattenedDrift (ν μ : ℝ) (i : Fin (Fintype.card (n × n × Bool))) :
    LipschitzWith (driftLipschitz (n := n) ν) (fun z => flattenedDrift ν μ z i) := by
  simpa only [flattenedDrift, Function.comp_def, mul_one] using
    (lipschitzWith_drift_coordinate ν μ (coordinateEquiv.symm i)).comp lipschitzWith_unflatten

lemma lipschitzWith_flattenedDiffusion (i : Fin (Fintype.card (n × n × Bool))) (a : Fin (Fintype.card (Bool × (n × n × Bool)))) :
    LipschitzWith (diffusionLipschitz (n := n)) (fun z => flattenedDiffusion z i a) := by
  simpa only [flattenedDiffusion, Function.comp_def, mul_one] using
    (lipschitzWith_diffusion_coordinate (coordinateEquiv.symm i) (noiseEquiv.symm a)).comp lipschitzWith_unflatten

lemma flattenedDrift_growth (ν μ : ℝ) (z : Fin (Fintype.card (n × n × Bool)) → ℝ)
    (i : Fin (Fintype.card (n × n × Bool))) :
    ‖flattenedDrift ν μ z i‖ ≤ (driftGrowth (n := n) ν μ : ℝ) * (1+‖z‖) :=
  (drift_growth ν μ (unflatten z) _).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (norm_unflatten_le z)) (driftGrowth ν μ).coe_nonneg)

lemma flattenedDiffusion_growth (z : Fin (Fintype.card (n × n × Bool)) → ℝ)
    (i : Fin (Fintype.card (n × n × Bool))) (a : Fin (Fintype.card (Bool × (n × n × Bool)))) :
    ‖flattenedDiffusion z i a‖ ≤ (diffusionGrowth (n := n) : ℝ) * (1+‖z‖) :=
  (diffusion_growth (unflatten z) _ _).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (norm_unflatten_le z)) (diffusionGrowth (n := n)).coe_nonneg)

/-- A closed real-coordinate SDE producer. All Picard convergence and horizon
moments are produced by the general theorem, not supplied as inputs. -/
theorem exists_unsquared_coordinate_solution {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : (Bool × (n × n × Bool)) → ℝ≥0 → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
    (ν μ : ℝ) (X₀ : Matrix n n ℂ) :
    ∃ Z : ℝ≥0 → Ω → n × n × Bool → ℝ,
    ∃ hZa : StronglyAdapted ℱ Z,
    ∃ hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω),
      (∀ t, MemLp (Z t) 2 P) ∧ (Z 0 =ᵐ[P] fun _ => coordinatesOfMatrix X₀) ∧
      (∀ T, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, t ≤ T → (∫ ω, ‖Z t ω‖ ^ 2 ∂P) ≤ C) ∧
      (∀ᵐ ω ∂P, ∀ T c, Z T ω c - Z 0 ω c -
        (∫ r in Ioc (0 : ℝ) (T : ℝ), drift ν μ (Z r.toNNReal ω) c) =
        ∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a)
          (fun t ω => diffusion (Z t ω) c a)
          (fun t => (lipschitzWith_diffusion_coordinate c a).continuous.comp_stronglyMeasurable (hZa t))
          (hZc.mono fun _ hc => (lipschitzWith_diffusion_coordinate c a).continuous.comp hc) T ω) := by
  let BF := fun a => B (noiseEquiv.symm a)
  let ξ : Ω → Fin (Fintype.card (n × n × Bool)) → ℝ :=
    fun _ i => coordinatesOfMatrix X₀ (coordinateEquiv.symm i)
  obtain ⟨Y, hYa, hYc, J, hY2, hY0, hcap, _, hcan⟩ :=
    GeneralL2PicardSDE.exists_general_sde _ _ BF (fun a => hB (noiseEquiv.symm a)) ℱ
      (fun a => hBa (noiseEquiv.symm a)) (fun a => hind (noiseEquiv.symm a))
      (flattenedDrift ν μ) flattenedDiffusion (driftLipschitz ν) diffusionLipschitz
      (driftGrowth ν μ) diffusionGrowth (lipschitzWith_flattenedDrift ν μ) lipschitzWith_flattenedDiffusion
      (flattenedDrift_growth ν μ) flattenedDiffusion_growth ξ stronglyMeasurable_const (memLp_const _)
  let Z := fun t ω => unflatten (Y t ω)
  have hZa : StronglyAdapted ℱ Z := fun t => lipschitzWith_unflatten.continuous.comp_stronglyMeasurable (hYa t)
  have hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω) :=
    hYc.mono fun _ hc => lipschitzWith_unflatten.continuous.comp hc
  have hZ2 t : MemLp (Z t) 2 P := by
    change MemLp (unflatten ∘ Y t) 2 P
    exact lipschitzWith_unflatten.comp_memLp (by funext c; rfl) (hY2 t)
  have hZ0 : Z 0 =ᵐ[P] fun _ => coordinatesOfMatrix X₀ := by
    filter_upwards [hY0] with ω hω
    funext c
    change Y 0 ω (coordinateEquiv c) = _
    rw [hω]
    simp only [ξ, Equiv.symm_apply_apply]
  refine ⟨Z, hZa, hZc, hZ2, hZ0, ?_, ?_⟩
  · intro T
    obtain ⟨C, hC, hCbound⟩ := hcap T
    refine ⟨C, hC, fun t ht => (integral_mono (hZ2 t).norm.integrable_sq (hY2 t).norm.integrable_sq
      (fun ω => sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr (norm_unflatten_le (Y t ω)))).trans (hCbound t ht)⟩
  · filter_upwards [hcan] with ω hω
    intro T c
    have he := hω T (coordinateEquiv c)
    dsimp only [flattenedDrift] at he
    simp only [Equiv.symm_apply_apply] at he
    change Z T ω c - Z 0 ω c - _ = _ at he
    apply he.trans
    rw [← (noiseEquiv (n := n)).sum_comp]
    apply Finset.sum_congr rfl
    intro a _
    simp only [flattenedDiffusion, BF, Z, Equiv.symm_apply_apply]

/-- A closed source-driver construction of the actual Hermitian unsquared
equation, with produced finite-horizon L² moments. No multiplicative process,
inverse, variation formula or state moment estimate is an input. -/
theorem exists_unsquared_L2_solution {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (B : (Bool × (n × n × Bool)) → ℝ≥0 → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (mB : ∀ a t, Measurable (B a t)) (hpath : iIndepFun (fun a ω t => B a t ω) P)
    (ν μ : ℝ) (X₀ : Matrix n n ℂ) (hX₀ : X₀.IsHermitian) :
    let ℱ := naturalFiltration mB
    let hBa : ∀ a, StronglyAdapted ℱ (B a) := stronglyAdapted_coordinate mB
    let hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P :=
      fun a _ _ hst => coordinate_increment_indep_past
        (fun q => (hB q).toIsPreBrownianReal) mB hpath a hst
    ∃ X : ℝ≥0 → Ω → Matrix n n ℂ,
    ∃ hXa : StronglyAdapted ℱ X,
    ∃ hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω),
      (∀ t, MemLp (X t) 2 P) ∧ (X 0 =ᵐ[P] fun _ => X₀) ∧
      (∀ T, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, t ≤ T → (∫ ω, ‖X t ω‖ ^ 2 ∂P) ≤ C) ∧
      (∀ t ω, (X t ω).IsHermitian) ∧
      (∀ᵐ ω ∂P, ∀ T r i j,
        matrixEntryCoordinate X r i j T ω - matrixEntryCoordinate X r i j 0 ω =
        (∫ u in Ioc (0 : ℝ) (T : ℝ),
          matrixEntryCoordinate (fun t ω => sourceDrift ν μ (X t ω)) r i j u.toNNReal ω) +
        coordinateItoSum hB ℱ hBa hind (fun q t ω => sourceDiffusion (X t ω) q)
          (fun q t => (continuous_sourceDiffusion q).comp_stronglyMeasurable (hXa t))
          (fun q => hXc.mono fun _ hc => (continuous_sourceDiffusion q).comp hc) r i j T ω) := by
  dsimp only
  let ℱ := naturalFiltration mB
  have hBa : ∀ a, StronglyAdapted ℱ (B a) := stronglyAdapted_coordinate mB
  have hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P :=
    fun a _ _ hst => coordinate_increment_indep_past
      (fun q => (hB q).toIsPreBrownianReal) mB hpath a hst
  obtain ⟨Z, hZa, hZc, hZ2, hZ0, hZcap, hcan⟩ :=
    exists_unsquared_coordinate_solution B hB ℱ hBa hind ν μ X₀
  let X := fun t ω => projectedMatrix (Z t ω)
  have hXa : StronglyAdapted ℱ X :=
    fun t => (projectedMatrix (n := n)).continuous.comp_stronglyMeasurable (hZa t)
  have hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) :=
    hZc.mono fun _ hc => (projectedMatrix (n := n)).continuous.comp hc
  have hX2 (t) : MemLp (X t) 2 P := by
    change MemLp ((projectedMatrix (n := n)) ∘ Z t) 2 P
    exact (projectedMatrix (n := n)).lipschitzWith.comp_memLp
      (map_zero (projectedMatrix (n := n))) (hZ2 t)
  have hX0 : X 0 =ᵐ[P] fun _ => X₀ := by
    filter_upwards [hZ0] with ω hz
    change projectedMatrix (Z 0 ω) = X₀
    rw [hz]
    change hermitianProjection (matrixOfCoordinates (coordinatesOfMatrix X₀)) = X₀
    rw [matrixOfCoordinates_coordinatesOfMatrix, hermitianProjection_eq X₀ hX₀]
  have hXh (t ω) : (X t ω).IsHermitian := hermitianProjection_isHermitian _
  let K := fun a t ω => sourceDiffusion (X t ω) a
  let D := fun t ω => sourceDrift ν μ (X t ω)
  have hKa a : StronglyAdapted ℱ (K a) :=
    fun t => (continuous_sourceDiffusion a).comp_stronglyMeasurable (hXa t)
  have hDa : StronglyAdapted ℱ D :=
    fun t => (continuous_sourceDrift ν μ).comp_stronglyMeasurable (hXa t)
  have hKc a : ∀ᵐ ω ∂P, Continuous (fun t => K a t ω) :=
    hXc.mono fun _ hc => (continuous_sourceDiffusion a).comp hc
  have hDc : ∀ᵐ ω ∂P, Continuous (fun t => D t ω) :=
    hXc.mono fun _ hc => (continuous_sourceDrift ν μ).comp hc
  have hZH := hermitian_of_matrix_coordinate_residual B hB ℱ hBa hind Z X₀ hX₀ hZ0
    K D hKa hDa hKc hDc
    (fun a t ω => sourceDiffusion_isHermitian _ (hXh t ω) a)
    (fun t ω => sourceDrift_isHermitian ν μ _ (hXh t ω)) (by
      filter_upwards [hcan] with ω hω
      intro T r i j
      exact hω T (i,j,r))
  have hcoord : ∀ᵐ ω ∂P, ∀ T r i j, matrixEntryCoordinate X r i j T ω = Z T ω (i,j,r) := by
    filter_upwards [hZH] with ω hω
    intro T r i j
    change coordinatesOfMatrix (projectedMatrix (Z T ω)) (i,j,r) = _
    rw [projectedMatrix_eq_of_isHermitian _ (hω T)]
    exact congrFun (coordinatesOfMatrix_matrixOfCoordinates (Z T ω)) (i,j,r)
  refine ⟨X, hXa, hXc, hX2, hX0, ?_, hXh, ?_⟩
  · intro T
    obtain ⟨C, hC, hc⟩ := hZcap T
    refine ⟨‖(projectedMatrix (n := n))‖ ^ 2 * C, mul_nonneg (sq_nonneg _) hC, ?_⟩
    intro t ht
    calc
      _ ≤ ∫ ω, ‖(projectedMatrix (n := n))‖ ^ 2 * ‖Z t ω‖ ^ 2 ∂P := by
        apply integral_mono (hX2 t).norm.integrable_sq
          ((hZ2 t).norm.integrable_sq.const_mul _)
        intro ω
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
          ((projectedMatrix (n := n)).le_opNorm (Z t ω)) 2
      _ = ‖(projectedMatrix (n := n))‖ ^ 2 * (∫ ω, ‖Z t ω‖ ^ 2 ∂P) := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hc t ht) (sq_nonneg _)
  · filter_upwards [hcan, hcoord] with ω hω he
    intro T r i j
    rw [he T r i j, he 0 r i j]
    have h := hω T (i,j,r)
    change _ - _ - (∫ u in Ioc (0 : ℝ) (T : ℝ),
      matrixEntryCoordinate D r i j u.toNNReal ω) =
      coordinateItoSum hB ℱ hBa hind K hKa hKc r i j T ω at h
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

end MatrixBougerol.UnsquaredL2Construction
