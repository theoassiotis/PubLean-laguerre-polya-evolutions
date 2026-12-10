module

public import MatrixBougerol.Equation6CoordinateLipschitz
public import MatrixBougerol.GeneralL2PicardSDE
public import MatrixBougerol.HermitianForcingIntegral
public import MatrixBougerol.FiniteBrownianFiltration

/-!
# Global L² strong construction for equation (6)

The actual general nonzero-drift Picard producer is applied to the source's
proved globally Lipschitz real-coordinate extension. Hermiticity is obtained
from the genuine integral equation. No source solution, convergence, moment
envelope or invariance premise is accepted.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open LaguerreGeneral.Internal
open MatrixBougerol.MultiplicativeCoordinates MatrixBougerol.Equation6CoordinateLipschitz
open MatrixBougerol.HermitianForcingIntegral

namespace MatrixBougerol.Equation6L2Construction

variable {n Ω : Type*} [Fintype n] [DecidableEq n]

noncomputable def coordinateEquiv : (n × n × Bool) ≃ Fin (Fintype.card (n × n × Bool)) :=
  Fintype.equivFin _

noncomputable def unflatten (z : Fin (Fintype.card (n × n × Bool)) → ℝ) : n × n × Bool → ℝ :=
  fun c => z (coordinateEquiv c)

omit [DecidableEq n] in
lemma norm_unflatten_le (z : Fin (Fintype.card (n × n × Bool)) → ℝ) : ‖unflatten z‖ ≤ ‖z‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr
  intro c
  exact norm_le_pi_norm z _

omit [DecidableEq n] in
lemma lipschitzWith_unflatten : LipschitzWith 1 (unflatten (n := n)) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  have he : unflatten z - unflatten w = unflatten (z-w) := by funext c; rfl
  simpa only [dist_eq_norm, he, NNReal.coe_one, one_mul] using norm_unflatten_le (z-w)

noncomputable def flattenedDrift (s : ℂ) (z : Fin (Fintype.card (n × n × Bool)) → ℝ)
    (i : Fin (Fintype.card (n × n × Bool))) : ℝ := drift s (unflatten z) (coordinateEquiv.symm i)

noncomputable def flattenedDiffusion (z : Fin (Fintype.card (n × n × Bool)) → ℝ)
    (i a : Fin (Fintype.card (n × n × Bool))) : ℝ :=
  diffusion (unflatten z) (coordinateEquiv.symm i) (coordinateEquiv.symm a)

lemma lipschitzWith_flattenedDrift (s : ℂ) (i : Fin (Fintype.card (n × n × Bool))) :
    LipschitzWith (driftLipschitz (n := n) s) (fun z => flattenedDrift s z i) := by
  simpa only [flattenedDrift, Function.comp_def, mul_one] using
    (lipschitzWith_drift_coordinate s (coordinateEquiv.symm i)).comp lipschitzWith_unflatten

lemma lipschitzWith_flattenedDiffusion (i a : Fin (Fintype.card (n × n × Bool))) :
    LipschitzWith (diffusionLipschitz (n := n)) (fun z => flattenedDiffusion z i a) := by
  simpa only [flattenedDiffusion, Function.comp_def, mul_one] using
    (lipschitzWith_diffusion_coordinate (coordinateEquiv.symm i) (coordinateEquiv.symm a)).comp lipschitzWith_unflatten

lemma flattenedDrift_growth (s : ℂ) (z : Fin (Fintype.card (n × n × Bool)) → ℝ)
    (i : Fin (Fintype.card (n × n × Bool))) :
    ‖flattenedDrift s z i‖ ≤ (driftGrowth (n := n) s : ℝ) * (1+‖z‖) :=
  (drift_growth s (unflatten z) _).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (norm_unflatten_le z)) (driftGrowth s).coe_nonneg)

lemma flattenedDiffusion_growth (z : Fin (Fintype.card (n × n × Bool)) → ℝ)
    (i a : Fin (Fintype.card (n × n × Bool))) :
    ‖flattenedDiffusion z i a‖ ≤ (diffusionGrowth (n := n) : ℝ) * (1+‖z‖) :=
  (diffusion_growth (unflatten z) _ _).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (norm_unflatten_le z)) (diffusionGrowth (n := n)).coe_nonneg)

/-- A closed real-coordinate SDE producer. All Picard convergence and horizon
moments are produced by the general theorem, not supplied as inputs. -/
theorem exists_coordinate_solution {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : (n × n × Bool) → ℝ≥0 → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
    (s : ℂ) (X₀ : Matrix n n ℂ) :
    ∃ Z : ℝ≥0 → Ω → n × n × Bool → ℝ,
    ∃ hZa : StronglyAdapted ℱ Z,
    ∃ hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω),
      (∀ t, MemLp (Z t) 2 P) ∧ (Z 0 =ᵐ[P] fun _ => coordinatesOfMatrix X₀) ∧
      (∀ T, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, t ≤ T → (∫ ω, ‖Z t ω‖ ^ 2 ∂P) ≤ C) ∧
      (∀ᵐ ω ∂P, ∀ T c, Z T ω c - Z 0 ω c -
        (∫ r in Ioc (0 : ℝ) (T : ℝ), drift s (Z r.toNNReal ω) c) =
        ∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a)
          (fun t ω => diffusion (Z t ω) c a)
          (fun t => (lipschitzWith_diffusion_coordinate c a).continuous.comp_stronglyMeasurable (hZa t))
          (hZc.mono fun _ hc => (lipschitzWith_diffusion_coordinate c a).continuous.comp hc) T ω) := by
  let BF := fun a => B (coordinateEquiv.symm a)
  let ξ : Ω → Fin (Fintype.card (n × n × Bool)) → ℝ :=
    fun _ i => coordinatesOfMatrix X₀ (coordinateEquiv.symm i)
  obtain ⟨Y, hYa, hYc, J, hY2, hY0, hcap, _, hcan⟩ :=
    GeneralL2PicardSDE.exists_general_sde _ _ BF (fun a => hB (coordinateEquiv.symm a)) ℱ
      (fun a => hBa (coordinateEquiv.symm a)) (fun a => hind (coordinateEquiv.symm a))
      (flattenedDrift s) flattenedDiffusion (driftLipschitz s) diffusionLipschitz
      (driftGrowth s) diffusionGrowth (lipschitzWith_flattenedDrift s) lipschitzWith_flattenedDiffusion
      (flattenedDrift_growth s) flattenedDiffusion_growth ξ stronglyMeasurable_const (memLp_const _)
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
    rw [← (coordinateEquiv (n := n)).sum_comp]
    apply Finset.sum_congr rfl
    intro a _
    simp only [flattenedDiffusion, BF, Z, Equiv.symm_apply_apply]

omit [DecidableEq n] in



theorem hermitian_of_matrix_coordinate_residual {α : Type*} [Fintype α]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : α → ℝ≥0 → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
    (Z : ℝ≥0 → Ω → n × n × Bool → ℝ) (X₀ : Matrix n n ℂ) (hX₀ : X₀.IsHermitian)
    (hZ0 : Z 0 =ᵐ[P] fun _ => coordinatesOfMatrix X₀)
    (K : α → ℝ≥0 → Ω → Matrix n n ℂ) (D : ℝ≥0 → Ω → Matrix n n ℂ)
    (hKa : ∀ a, StronglyAdapted ℱ (K a)) (hDa : StronglyAdapted ℱ D)
    (hKc : ∀ a, ∀ᵐ ω ∂P, Continuous (fun t => K a t ω))
    (hDc : ∀ᵐ ω ∂P, Continuous (fun t => D t ω))
    (hKh : ∀ a t ω, (K a t ω).IsHermitian) (hDh : ∀ t ω, (D t ω).IsHermitian)
    (hZI : ∀ᵐ ω ∂P, ∀ T r i j, Z T ω (i,j,r) - Z 0 ω (i,j,r) -
      (∫ u in Ioc (0 : ℝ) (T : ℝ), entry r i j (D u.toNNReal ω)) =
      ∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a)
        (fun t ω => entry r i j (K a t ω)) (entry_adapted ℱ _ (hKa a) r i j)
        (entry_continuous _ (hKc a) r i j) T ω) :
    ∀ᵐ ω ∂P, ∀ T, (matrixOfCoordinates (Z T ω)).IsHermitian := by
  let F := forcingIntegral hB ℱ hBa hind K D hKa hDa hKc hDc
  have hF := (forcingIntegral_spec hB ℱ hBa hind K D hKa hDa hKc hDc hKh hDh).2
  have hFc := forcingIntegral_coordinate_eq hB ℱ hBa hind K D hKa hDa hKc hDc
  filter_upwards [hZ0, hZI, hF, hFc] with ω hz hi hf hc
  intro T
  have hec (r : Bool) (i j : n) : Z T ω (i,j,r) = entry r i j X₀ + entry r i j (F T ω) := by
    have h := hi T r i j
    have h' := hc T r i j
    have hz' : Z 0 ω (i,j,r) = entry r i j X₀ := congrFun hz (i,j,r)
    rw [hz'] at h
    change entry r i j (F T ω) = _ at h'
    linarith
  have he : matrixOfCoordinates (Z T ω) = X₀ + F T ω := by
    apply Matrix.ext
    intro i j
    apply Complex.ext
    · exact hec false i j
    · exact hec true i j
  rw [he]
  exact hX₀.add (hf.2.2 T)

/-- The literal square-root diffusion in equation (6). -/
noncomputable def paperDiffusion (a : n × n × Bool) (X : Matrix n n ℂ) : Matrix n n ℂ :=
  NoiseAlgebra.direction a * CFC.sqrt ((1 / 2 : ℝ) • (1 + X ^ 2)) +
    CFC.sqrt ((1 / 2 : ℝ) • (1 + X ^ 2)) * (NoiseAlgebra.direction a)ᴴ

lemma paperDiffusion_projected (z : n × n × Bool → ℝ) (a : n × n × Bool) :
    paperDiffusion a (projectedMatrix z) = matrixOfCoordinates (fun c => diffusion z c a) := by
  change paperDiffusion a (projectedMatrix z) =
    matrixOfCoordinates (coordinatesOfMatrix (SDECoefficients.diffusionDirection (NoiseAlgebra.direction a) (projectedMatrix z)))
  rw [matrixOfCoordinates_coordinatesOfMatrix]
  have hh : (projectedMatrix z).IsHermitian := hermitianProjection_isHermitian (matrixOfCoordinates z)
  exact (SDECoefficients.diffusionDirection_eq_paper (NoiseAlgebra.direction a) (projectedMatrix z) hh).symm

lemma paperDiffusion_coordinate {Ω : Type*} (Z : ℝ≥0 → Ω → n × n × Bool → ℝ)
    (a : n × n × Bool) (r : Bool) (i j : n) :
    MatrixBougerol.MatrixItoProduct.matrixEntryCoordinate
      (fun t ω => paperDiffusion a (projectedMatrix (Z t ω))) r i j =
      (fun t ω => diffusion (Z t ω) (i,j,r) a) := by
  funext t ω
  dsimp only [MatrixBougerol.MatrixItoProduct.matrixEntryCoordinate, MatrixBougerol.ComplexItoProduct.complexCoordinate]
  rw [paperDiffusion_projected]
  cases r <;> rfl

/-- Closed global L² strong existence for the literal matrix SDE (6).
Hermiticity, the finite-horizon moment bound and the actual canonical integral
equation are produced here. No source solution or convergence is assumed. -/
theorem exists_equation6_l2_solution {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : (n × n × Bool) → ℝ≥0 → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
    (s : ℂ) (X₀ : Matrix n n ℂ) (hX₀ : X₀.IsHermitian) :
    ∃ X : ℝ≥0 → Ω → Matrix n n ℂ,
    ∃ _hXa : StronglyAdapted ℱ X,
    ∃ _hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω),
    ∃ hσa : ∀ a r i j, StronglyAdapted ℱ (MatrixBougerol.MatrixItoProduct.matrixEntryCoordinate
      (fun t ω => paperDiffusion a (X t ω)) r i j),
    ∃ hσc : ∀ a r i j, ∀ᵐ ω ∂P, Continuous (fun t =>
      MatrixBougerol.MatrixItoProduct.matrixEntryCoordinate (fun t ω => paperDiffusion a (X t ω)) r i j t ω),
      (∀ t ω, (X t ω).IsHermitian) ∧ (X 0 =ᵐ[P] fun _ => X₀) ∧
      (∀ t, MemLp (X t) 2 P) ∧
      (∀ T, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, t ≤ T → (∫ ω, ‖X t ω‖ ^ 2 ∂P) ≤ C) ∧
      (∀ᵐ ω ∂P, ∀ T r i j,
        MatrixBougerol.MatrixItoProduct.matrixEntryCoordinate X r i j T ω -
        MatrixBougerol.MatrixItoProduct.matrixEntryCoordinate X r i j 0 ω -
        (∫ u in Ioc (0 : ℝ) (T : ℝ), MatrixBougerol.MatrixItoProduct.matrixEntryCoordinate
          (fun t ω => SDECoefficients.drift s (X t ω)) r i j u.toNNReal ω) =
        ∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a)
          (MatrixBougerol.MatrixItoProduct.matrixEntryCoordinate (fun t ω => paperDiffusion a (X t ω)) r i j)
          (hσa a r i j) (hσc a r i j) T ω) := by
  obtain ⟨Z, hZa, hZc, hZ2, hZ0, hcap, hZI⟩ := exists_coordinate_solution B hB ℱ hBa hind s X₀
  let K := fun a t ω => matrixOfCoordinates (fun c => diffusion (Z t ω) c a)
  let D := fun t ω => matrixOfCoordinates (drift s (Z t ω))
  have hKa a : StronglyAdapted ℱ (K a) := fun t => matrixLinear.cont.comp_stronglyMeasurable
    ((continuous_apply a).comp_stronglyMeasurable (Equation6CoordinateLipschitz.lipschitzWith_diffusionFamily.continuous.comp_stronglyMeasurable (hZa t)))
  have hKc a : ∀ᵐ ω ∂P, Continuous (fun t => K a t ω) := hZc.mono fun _ hc =>
    matrixLinear.cont.comp ((continuous_apply a).comp (Equation6CoordinateLipschitz.lipschitzWith_diffusionFamily.continuous.comp hc))
  have hDa : StronglyAdapted ℱ D := fun t => matrixLinear.cont.comp_stronglyMeasurable
    ((lipschitzWith_drift s).continuous.comp_stronglyMeasurable (hZa t))
  have hDc : ∀ᵐ ω ∂P, Continuous (fun t => D t ω) := hZc.mono fun _ hc =>
    matrixLinear.cont.comp ((lipschitzWith_drift s).continuous.comp hc)
  have hZI' : ∀ᵐ ω ∂P, ∀ T r i j, Z T ω (i,j,r) - Z 0 ω (i,j,r) -
      (∫ u in Ioc (0 : ℝ) (T : ℝ), entry r i j (D u.toNNReal ω)) =
      ∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a)
        (fun t ω => entry r i j (K a t ω)) (entry_adapted ℱ _ (hKa a) r i j)
        (entry_continuous _ (hKc a) r i j) T ω := by
    filter_upwards [hZI] with ω hω
    intro T r i j
    cases r <;> exact hω T _
  have hZh := hermitian_of_matrix_coordinate_residual B hB ℱ hBa hind Z X₀ hX₀ hZ0
    K D hKa hDa hKc hDc (fun a t ω => diffusion_isHermitian (Z t ω) a)
    (fun t ω => drift_isHermitian s (Z t ω)) hZI'
  let X := fun t ω => projectedMatrix (Z t ω)
  have hXa : StronglyAdapted ℱ X := fun t => projectedMatrix.cont.comp_stronglyMeasurable (hZa t)
  have hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) := hZc.mono fun _ hc => projectedMatrix.cont.comp hc
  have hXZ : ∀ᵐ ω ∂P, ∀ t, X t ω = matrixOfCoordinates (Z t ω) :=
    hZh.mono fun ω h t => projectedMatrix_eq_of_isHermitian _ (h t)
  have hσa a r i j : StronglyAdapted ℱ (MatrixBougerol.MatrixItoProduct.matrixEntryCoordinate
      (fun t ω => paperDiffusion a (X t ω)) r i j) := by
    rw [show (fun t ω => paperDiffusion a (X t ω)) = (fun t ω => paperDiffusion a (projectedMatrix (Z t ω))) from rfl,
      paperDiffusion_coordinate]
    exact fun t => (lipschitzWith_diffusion_coordinate (i,j,r) a).continuous.comp_stronglyMeasurable (hZa t)
  have hσc a r i j : ∀ᵐ ω ∂P, Continuous (fun t =>
      MatrixBougerol.MatrixItoProduct.matrixEntryCoordinate (fun t ω => paperDiffusion a (X t ω)) r i j t ω) := by
    change ∀ᵐ ω ∂P, Continuous (fun t => MatrixBougerol.MatrixItoProduct.matrixEntryCoordinate
      (fun t ω => paperDiffusion a (projectedMatrix (Z t ω))) r i j t ω)
    rw [paperDiffusion_coordinate]
    exact hZc.mono fun _ hc => (lipschitzWith_diffusion_coordinate (i,j,r) a).continuous.comp hc
  have hX2 t : MemLp (X t) 2 P := by
    change MemLp ((projectedMatrix (n := n)) ∘ Z t) 2 P
    exact (projectedMatrix (n := n)).lipschitzWith.comp_memLp (map_zero _) (hZ2 t)
  refine ⟨X, hXa, hXc, hσa, hσc, fun t ω => hermitianProjection_isHermitian _, ?_, hX2, ?_, ?_⟩
  · filter_upwards [hZ0] with ω hω
    change projectedMatrix (Z 0 ω) = X₀
    rw [hω]
    change hermitianProjection (matrixOfCoordinates (coordinatesOfMatrix X₀)) = X₀
    rw [matrixOfCoordinates_coordinatesOfMatrix]
    exact hermitianProjection_eq _ hX₀
  · intro T
    obtain ⟨C, hC, hc⟩ := hcap T
    refine ⟨‖(projectedMatrix (n := n))‖ ^ 2 * C, mul_nonneg (sq_nonneg _) hC, ?_⟩
    intro t ht
    calc
      _ ≤ ∫ ω, ‖(projectedMatrix (n := n))‖ ^ 2 * ‖Z t ω‖ ^ 2 ∂P :=
        integral_mono (hX2 t).norm.integrable_sq ((hZ2 t).norm.integrable_sq.const_mul _)
          (fun ω => by
            have h := projectedMatrix.le_opNorm (Z t ω)
            change ‖X t ω‖ ≤ _ at h
            nlinarith only [h, norm_nonneg (X t ω), norm_nonneg (Z t ω), norm_nonneg (projectedMatrix (n := n))])
      _ = ‖(projectedMatrix (n := n))‖ ^ 2 * ∫ ω, ‖Z t ω‖ ^ 2 ∂P := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hc t ht) (sq_nonneg _)
  · have hI a r i j : continuousLocalIto (hB a) ℱ (hBa a) (hind a)
        (MatrixBougerol.MatrixItoProduct.matrixEntryCoordinate (fun t ω => paperDiffusion a (X t ω)) r i j)
        (hσa a r i j) (hσc a r i j) =
      continuousLocalIto (hB a) ℱ (hBa a) (hind a) (fun t ω => diffusion (Z t ω) (i,j,r) a)
        (fun t => (lipschitzWith_diffusion_coordinate (i,j,r) a).continuous.comp_stronglyMeasurable (hZa t))
        (hZc.mono fun _ hc => (lipschitzWith_diffusion_coordinate (i,j,r) a).continuous.comp hc) := by
      exact MatrixBougerol.ContinuousMatrixItoProduct.continuousLocalIto_eq_of_integrand_eq
        (hB a) ℱ (hBa a) (hind a) _ _ _ _ _ _ (paperDiffusion_coordinate Z a r i j)
    filter_upwards [hZI, hXZ] with ω hi hx
    intro T r i j
    simp_rw [hI]
    have h := hi T (i,j,r)
    have he T : MatrixBougerol.MatrixItoProduct.matrixEntryCoordinate X r i j T ω = Z T ω (i,j,r) := by
      change entry r i j (X T ω) = _
      rw [hx T]
      cases r <;> rfl
    rw [he T, he 0]
    cases r <;> exact h

/-- The independent Brownian matrix model constructs the source solution in
its concrete common natural filtration, with no extra filtration premises. -/
theorem exists_equation6_l2_solution_natural {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : (n × n × Bool) → ℝ≥0 → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (mB : ∀ a t, Measurable (B a t)) (hpath : iIndepFun (fun a ω t => B a t ω) P)
    (s : ℂ) (X₀ : Matrix n n ℂ) (hX₀ : X₀.IsHermitian) :
    let ℱ := MatrixBougerol.FiniteBrownianFiltration.naturalFiltration mB
    let hBa := MatrixBougerol.FiniteBrownianFiltration.stronglyAdapted_coordinate mB
    let hind := fun a p q (hpq : p ≤ q) =>
      MatrixBougerol.FiniteBrownianFiltration.coordinate_increment_indep_past
        (fun a => (hB a).toIsPreBrownianReal) mB hpath a hpq
    ∃ X : ℝ≥0 → Ω → Matrix n n ℂ,
    ∃ _hXa : StronglyAdapted ℱ X,
    ∃ _hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω),
    ∃ hσa : ∀ a r i j, StronglyAdapted ℱ (MatrixBougerol.MatrixItoProduct.matrixEntryCoordinate
      (fun t ω => paperDiffusion a (X t ω)) r i j),
    ∃ hσc : ∀ a r i j, ∀ᵐ ω ∂P, Continuous (fun t =>
      MatrixBougerol.MatrixItoProduct.matrixEntryCoordinate (fun t ω => paperDiffusion a (X t ω)) r i j t ω),
      (∀ t ω, (X t ω).IsHermitian) ∧ (X 0 =ᵐ[P] fun _ => X₀) ∧
      (∀ t, MemLp (X t) 2 P) ∧
      (∀ T, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, t ≤ T → (∫ ω, ‖X t ω‖ ^ 2 ∂P) ≤ C) ∧
      (∀ᵐ ω ∂P, ∀ T r i j,
        MatrixBougerol.MatrixItoProduct.matrixEntryCoordinate X r i j T ω -
        MatrixBougerol.MatrixItoProduct.matrixEntryCoordinate X r i j 0 ω -
        (∫ u in Ioc (0 : ℝ) (T : ℝ), MatrixBougerol.MatrixItoProduct.matrixEntryCoordinate
          (fun t ω => SDECoefficients.drift s (X t ω)) r i j u.toNNReal ω) =
        ∑ a, continuousLocalIto (hB a) ℱ (hBa a) (hind a)
          (MatrixBougerol.MatrixItoProduct.matrixEntryCoordinate (fun t ω => paperDiffusion a (X t ω)) r i j)
          (hσa a r i j) (hσc a r i j) T ω) := by
  exact exists_equation6_l2_solution B hB
    (MatrixBougerol.FiniteBrownianFiltration.naturalFiltration mB)
    (MatrixBougerol.FiniteBrownianFiltration.stronglyAdapted_coordinate mB)
    (fun a _ _ hpq => MatrixBougerol.FiniteBrownianFiltration.coordinate_increment_indep_past
      (fun a => (hB a).toIsPreBrownianReal) mB hpath a hpq) s X₀ hX₀

end MatrixBougerol.Equation6L2Construction
