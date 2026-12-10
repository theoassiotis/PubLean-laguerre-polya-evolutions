import ISDE.Finite.MatrixUnitaryCovariance
import ISDE.Finite.MatrixMultiplicativeRestart
import ISDE.Finite.MatrixAffineParameterLaw
import MatrixBougerol.BrownianCharacterizationAssembly
import MatrixBougerol.BrownianRotationSubstitution

/-! Unitary invariance of the actual finite matrix diffusion. The rotation
acts on all real and imaginary Brownian coordinates, preserving the
product Gaussian increment law in the original filtration. -/

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology Matrix.Norms.L2Operator

namespace ISDE.Finite

open LaguerreGeneral.Internal
open MatrixBougerol.BrownianCharacterizationAssembly
open MatrixBougerol.FiniteBrownianFiltration
open MatrixBougerol.MultiplicativeCoordinates
open MatrixBougerol.MatrixItoProduct MatrixBougerol.MatrixProcessItoProduct
open MatrixBougerol.VariationIto
open MatrixBougerol.CanonicalItoLeftSum MatrixBougerol.InitiallyKnownItoReversal

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Unitary conjugation's real coordinates in the source driver indexing. -/
noncomputable def unitarySourceRotation (U : Matrix.unitaryGroup (Fin N) ℂ)
    (a u : MatrixDriverIndex N) : ℝ :=
  unitaryDriverCoefficient U (matrixDriver N a) (matrixDriver N u)

private theorem unitarySourceRotation_rows (U : Matrix.unitaryGroup (Fin N) ℂ)
    (a b : MatrixDriverIndex N) :
    (∑ u, unitarySourceRotation U a u * unitarySourceRotation U b u) =
      if a = b then 1 else 0 := by
  let f (u : MatrixDriver N) :=
    unitaryDriverCoefficient U (matrixDriver N a) u *
      unitaryDriverCoefficient U (matrixDriver N b) u
  calc
    _ = ∑ u : MatrixDriver N, f u := (matrixDriver N).sum_comp f
    _ = _ := by
      simpa only [f, Equiv.apply_eq_iff_eq] using
        sum_unitaryDriverCoefficient_mul U (matrixDriver N a) (matrixDriver N b)

private theorem sum_rotatedWeights_sq (U : Matrix.unitaryGroup (Fin N) ℂ)
    (θ : MatrixDriverIndex N → ℝ) :
    (∑ u, (∑ a, θ a * unitarySourceRotation U a u) ^ 2) = ∑ a, θ a ^ 2 := by
  calc
    _ = ∑ u, ∑ a, ∑ b, (θ a * unitarySourceRotation U a u) *
        (θ b * unitarySourceRotation U b u) := by
      simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
    _ = ∑ a, ∑ b, ∑ u, (θ a * unitarySourceRotation U a u) *
        (θ b * unitarySourceRotation U b u) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ b, (θ a * θ b) * (if a = b then 1 else 0) := by
      simp_rw [mul_mul_mul_comm (θ _) _ (θ _), ← Finset.mul_sum, unitarySourceRotation_rows]
    _ = _ := by simp [mul_ite, pow_two]

private noncomputable def rotateVector (U : Matrix.unitaryGroup (Fin N) ℂ)
    (x : MatrixDriverIndex N → ℝ) (a : MatrixDriverIndex N) : ℝ :=
  ∑ u, unitarySourceRotation U a u * x u

private theorem continuous_rotateVector (U : Matrix.unitaryGroup (Fin N) ℂ) :
    Continuous (rotateVector U) := by
  apply continuous_pi
  intro a
  exact continuous_finsetSum _ fun u _ => continuous_const.mul (continuous_apply u)

private theorem rotateVector_sub (U : Matrix.unitaryGroup (Fin N) ℂ)
    (x y : MatrixDriverIndex N → ℝ) : rotateVector U (x - y) = rotateVector U x - rotateVector U y := by
  funext a
  simp [rotateVector, mul_sub, Finset.sum_sub_distrib]

private theorem rotateVector_hasLaw (U : Matrix.unitaryGroup (Fin N) ℂ)
    (v : ℝ≥0) {X : Ω → MatrixDriverIndex N → ℝ}
    (hX : HasLaw X (Measure.pi (fun _ : MatrixDriverIndex N => gaussianReal 0 v)) P) :
    HasLaw (fun ω => rotateVector U (X ω))
      (Measure.pi (fun _ : MatrixDriverIndex N => gaussianReal 0 v)) P := by
  have hm := (continuous_rotateVector U).measurable.comp_aemeasurable hX.aemeasurable
  refine ⟨hm, map_eq_pi_gaussianReal_of_linearProjections _ hm v ?_⟩
  intro θ
  let θ' (u : MatrixDriverIndex N) := ∑ a, θ a * unitarySourceRotation U a u
  have hProj : HasLaw (linearProjection θ')
      (gaussianReal 0 (v * (∑ u, θ' u ^ 2).toNNReal))
      (Measure.pi (fun _ : MatrixDriverIndex N => gaussianReal 0 v)) :=
    ⟨(linearProjection θ').continuous.measurable.aemeasurable,
      map_linearProjection_pi_gaussianReal θ' v⟩
  have hp := hProj.comp hX
  rw [show (∑ u, θ' u ^ 2) = ∑ a, θ a ^ 2 from sum_rotatedWeights_sq U θ] at hp
  apply hp.congr
  filter_upwards with ω
  change _ = linearProjection θ' (X ω)
  rw [linearProjection_apply]
  change (∑ a, θ a * ∑ u, unitarySourceRotation U a u * X ω u) =
    ∑ u, (∑ a, θ a * unitarySourceRotation U a u) * X ω u
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- The literal rotated Brownian coordinates. -/
noncomputable def unitaryRotatedBrownian
    (D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P)
    (U : Matrix.unitaryGroup (Fin N) ℂ) (a : MatrixDriverIndex N) (t : ℝ≥0) (ω : Ω) : ℝ :=
  rotateVector U (fun u => D.B u t ω) a

omit [IsProbabilityMeasure P] in
private theorem rotatedBrownian_stronglyAdapted
    (D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P)
    (U : Matrix.unitaryGroup (Fin N) ℂ) :
    StronglyAdapted D.filtration (fun t ω a => unitaryRotatedBrownian D U a t ω) := by
  intro t
  have hu (u : MatrixDriverIndex N) : Measurable[D.filtration t] (D.B u t) :=
    (D.adapted u t).measurable
  have hm := @Measurable.of_eval Ω (MatrixDriverIndex N) (fun _ => ℝ) (D.filtration t) _ _ hu
  have hs := @Measurable.stronglyMeasurable Ω _ _ (D.filtration t) _ _ _ _ _ hm
  exact (continuous_rotateVector U).comp_stronglyMeasurable hs

omit [IsProbabilityMeasure P] in
private theorem rotatedBrownian_joint_increment
    (D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P)
    (U : Matrix.unitaryGroup (Fin N) ℂ)
    (hJoint : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω u => D.B u t ω - D.B u s ω) inferInstance) (D.filtration s) P)
    (s t : ℝ≥0) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω a =>
      unitaryRotatedBrownian D U a t ω - unitaryRotatedBrownian D U a s ω) inferInstance)
      (D.filtration s) P := by
  have hEq : (fun ω a => unitaryRotatedBrownian D U a t ω - unitaryRotatedBrownian D U a s ω) =
      fun ω => rotateVector U (fun u => D.B u t ω - D.B u s ω) := by
    funext ω
    exact (rotateVector_sub U (fun u => D.B u t ω) (fun u => D.B u s ω)).symm
  rw [hEq]
  apply indep_of_indep_of_le_left (hJoint s t hst)
  let f (ω : Ω) (u : MatrixDriverIndex N) := D.B u t ω - D.B u s ω
  have hf : Measurable[MeasurableSpace.comap f inferInstance] f := measurable_iff_comap_le.mpr le_rfl
  exact ((continuous_rotateVector U).measurable.comp hf).comap_le

private theorem rotatedBrownian_family
    (D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P)
    (U : Matrix.unitaryGroup (Fin N) ℂ)
    (hPath : iIndepFun (fun u ω t => D.B u t ω) P)
    (hJoint : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω u => D.B u t ω - D.B u s ω) inferInstance) (D.filtration s) P) :
    (∀ a, IsBrownianReal (unitaryRotatedBrownian D U a) P) ∧
      iIndepFun (fun a ω t => unitaryRotatedBrownian D U a t ω) P := by
  let Z (t : ℝ≥0) (ω : Ω) (a : MatrixDriverIndex N) := unitaryRotatedBrownian D U a t ω
  refine (brownian_family_of_gaussian_increments D.filtration Z
    (rotatedBrownian_stronglyAdapted D U) ?_ ?_ ?_
    (rotatedBrownian_joint_increment D U hJoint)).2
  · filter_upwards [ae_all_iff.mpr fun u => (D.brownian u).cont] with ω hω
    exact (continuous_rotateVector U).comp (continuous_pi hω)
  · filter_upwards [ae_all_iff.mpr fun u => (D.brownian u).toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hω
    funext a
    simp [Z, unitaryRotatedBrownian, rotateVector, hω]
  · intro s t hst
    have hLaw : HasLaw (fun ω (u : MatrixDriverIndex N) => D.B u t ω - D.B u s ω)
        (Measure.pi (fun _ : MatrixDriverIndex N => gaussianReal 0 (t - s))) P := by
      exact (hPath.comp (fun _ (p : ℝ≥0 → ℝ) => p t - p s)
        (fun _ => (measurable_pi_apply t).sub (measurable_pi_apply s))).hasLaw_pi
        (fun u => by
          have hdist : nndist (t : ℝ) (s : ℝ) = t - s := by
            apply NNReal.eq
            rw [← dist_nndist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ (t : ℝ) from hst)),
              NNReal.coe_sub hst]
          have hSub := (D.brownian u).toIsPreBrownianReal.hasLaw_sub t s
          change HasLaw (fun ω => D.B u t ω - D.B u s ω)
            (gaussianReal 0 (nndist (t : ℝ) (s : ℝ))) P at hSub
          rw [hdist] at hSub
          exact hSub)
    apply (rotateVector_hasLaw U _ hLaw).congr
    filter_upwards with ω
    exact (rotateVector_sub U (fun u => D.B u t ω) (fun u => D.B u s ω)).symm


/-- The rotated independent Brownian basis has the same filtration and
the exact rotation of all real matrix drivers. -/
noncomputable def unitaryRotatedSourceBrownianBasis
    (D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P)
    (U : Matrix.unitaryGroup (Fin N) ℂ)
    (hPath : iIndepFun (fun u ω t => D.B u t ω) P)
    (hJoint : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω u => D.B u t ω - D.B u s ω) inferInstance) (D.filtration s) P) :
    SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P where
  B := unitaryRotatedBrownian D U
  brownian := (rotatedBrownian_family D U hPath hJoint).1
  filtration := D.filtration
  adapted := fun a t => (continuous_apply a).comp_stronglyMeasurable
    (rotatedBrownian_stronglyAdapted D U t)
  independent := fun a s t hst => by
    let f (ω : Ω) (u : MatrixDriverIndex N) :=
      unitaryRotatedBrownian D U u t ω - unitaryRotatedBrownian D U u s ω
    have hf : Measurable[MeasurableSpace.comap f inferInstance] f := measurable_iff_comap_le.mpr le_rfl
    exact indep_of_indep_of_le_left (rotatedBrownian_joint_increment D U hJoint s t hst)
      ((measurable_pi_apply a).comp hf).comap_le
  cross := fun a b hab s t _ =>
    ((rotatedBrownian_family D U hPath hJoint).2.comp
      (fun _ (p : ℝ≥0 → ℝ) => p t - p s)
      (fun _ => (measurable_pi_apply t).sub (measurable_pi_apply s))).indepFun hab
  joint := fun a b _ s t hst => by
    let f (ω : Ω) (u : MatrixDriverIndex N) :=
      unitaryRotatedBrownian D U u t ω - unitaryRotatedBrownian D U u s ω
    have hf : Measurable[MeasurableSpace.comap f inferInstance] f := measurable_iff_comap_le.mpr le_rfl
    exact indep_of_indep_of_le_left (rotatedBrownian_joint_increment D U hJoint s t hst)
      (((measurable_pi_apply a).prodMk (measurable_pi_apply b)).comp hf).comap_le

theorem unitaryRotatedSourceBrownianBasis_pathIndependent
    (D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P)
    (U : Matrix.unitaryGroup (Fin N) ℂ)
    (hPath : iIndepFun (fun u ω t => D.B u t ω) P)
    (hJoint : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω u => D.B u t ω - D.B u s ω) inferInstance) (D.filtration s) P) :
    iIndepFun (fun a ω t => (unitaryRotatedSourceBrownianBasis D U hPath hJoint).B a t ω) P :=
  (rotatedBrownian_family D U hPath hJoint).2


private theorem constant_ito_eq_increment
    (D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P)
    (u : MatrixDriverIndex N) (c : ℝ) (T : ℝ≥0) :
    continuousLocalIto (D.brownian u) D.filtration (D.adapted u) (D.independent u)
      (fun _ _ => c) (fun _ => stronglyMeasurable_const)
      (Eventually.of_forall fun _ => continuous_const) T =ᵐ[P]
      fun ω => c * (D.B u T ω - D.B u 0 ω) := by
  have h := continuousLocalIto_leftSum_tendstoInMeasure (D.brownian u) D.filtration
    (D.adapted u) (D.independent u) (fun _ _ => c)
    (fun _ => stronglyMeasurable_const) (Eventually.of_forall fun _ => continuous_const) T
  let f ω := c * (D.B u T ω - D.B u 0 ω)
  have he : randomLeftSum (D.B u) (fun _ _ => c) T = fun _ => f := by
    funext n ω
    simp only [randomLeftSum, simpleItoSum, ← Finset.mul_sum, f]
    rw [Finset.sum_range_sub (fun i => D.B u (uniformItoTime T n i) ω) (n + 1),
      uniformItoTime_last, uniformItoTime_zero]
  rw [he] at h
  have hf : Measurable f := measurable_const.mul
    ((((D.adapted u T).mono (D.filtration.le T)).measurable).sub
      ((D.adapted u 0).mono (D.filtration.le 0)).measurable)
  exact tendstoInMeasure_ae_unique h (tendstoInMeasure_of_tendsto_ae
    (fun _ => hf.aestronglyMeasurable) (Eventually.of_forall fun _ => tendsto_const_nhds))

/-- Genuine local integrals against one rotated driver expand in the
original Brownian family, with the same scalar predictable integrand. -/
theorem continuousLocalIto_unitaryRotated
    (D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P)
    (U : Matrix.unitaryGroup (Fin N) ℂ)
    (hPath : iIndepFun (fun u ω t => D.B u t ω) P)
    (hJoint : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω u => D.B u t ω - D.B u s ω) inferInstance) (D.filtration s) P)
    (a : MatrixDriverIndex N) (F : ℝ≥0 → Ω → ℝ)
    (hFa : StronglyAdapted D.filtration F) (hFc : ∀ᵐ ω ∂P, Continuous (fun t => F t ω)) :
    let E := unitaryRotatedSourceBrownianBasis D U hPath hJoint
    ∀ᵐ ω ∂P, ∀ T,
      continuousLocalIto (E.brownian a) D.filtration (E.adapted a) (E.independent a)
        F hFa hFc T ω =
      ∑ u, continuousLocalIto (D.brownian u) D.filtration (D.adapted u) (D.independent u)
        (fun t w => F t w * unitarySourceRotation U a u)
        (fun t => (hFa t).mul stronglyMeasurable_const)
        (hFc.mono fun _ hc => hc.mul continuous_const) T ω := by
  dsimp only
  let E := unitaryRotatedSourceBrownianBasis D U hPath hJoint
  have hI (T : ℝ≥0) :
      (fun ω => E.B a T ω - E.B a 0 ω) =ᵐ[P]
      fun ω => ∑ u, continuousLocalIto (D.brownian u) D.filtration (D.adapted u) (D.independent u)
        (fun _ _ => unitarySourceRotation U a u) (fun _ => stronglyMeasurable_const)
        (Eventually.of_forall fun _ => continuous_const) T ω := by
    filter_upwards [ae_all_iff.mpr fun u =>
      constant_ito_eq_increment D u (unitarySourceRotation U a u) T] with ω hω
    rw [Finset.sum_congr rfl (fun u _ => hω u)]
    change (∑ u, unitarySourceRotation U a u * D.B u T ω) -
      (∑ u, unitarySourceRotation U a u * D.B u 0 ω) = _
    simp only [mul_sub, Finset.sum_sub_distrib]
  exact MatrixBougerol.BrownianRotationSubstitution.integral_substitution
    D.B D.brownian D.filtration D.adapted D.independent
    (E.B a) (E.brownian a) (E.adapted a) (E.independent a)
    (fun u _ _ => unitarySourceRotation U a u) (fun _ _ => stronglyMeasurable_const)
    (fun _ => Eventually.of_forall fun _ => continuous_const)
    (fun u => ‖unitarySourceRotation U a u‖₊)
    (fun _ => Eventually.of_forall fun _ _ => le_rfl) hI F hFa hFc


open MatrixBougerol.MatrixInfiniteTimePrimitive (coordinateMap)
open MatrixBougerol.ContinuousLocalItoLinearity MatrixBougerol.FiniteLinearItoAssembly
open MatrixBougerol.ContinuousMatrixItoProduct (continuousLocalIto_eq_of_integrand_eq)

private noncomputable def conjugateMatrixCLM (U : Matrix.unitaryGroup (Fin N) ℂ) :
    ComplexMatrix N →L[ℝ] ComplexMatrix N :=
  let F := Unitary.conjStarAlgAut ℝ (ComplexMatrix N) U
  (show ComplexMatrix N →ₗ[ℝ] ComplexMatrix N from
    { toFun := F, map_add' := map_add F, map_smul' := map_smul F }).toContinuousLinearMap

private theorem forwardMatrixNoise_conjugate (U : Matrix.unitaryGroup (Fin N) ℂ)
    (c : ℝ) (u : MatrixDriverIndex N) (M : ComplexMatrix N) :
    conjugateMatrixCLM U (forwardMatrixNoise c u M) =
      ∑ a, unitarySourceRotation U a u • forwardMatrixNoise c a (conjugateMatrixCLM U M) := by
  let F := Unitary.conjStarAlgAut ℝ (ComplexMatrix N) U
  let A := F (matrixDirection (matrixDriver N u))
  have h := sum_smul_matrixDirection (coordinatesOfMatrix A)
  change (∑ a : MatrixDriver N, coordinatesOfMatrix A a • matrixDirection a) =
    matrixOfCoordinates (coordinatesOfMatrix A) at h
  rw [matrixOfCoordinates_coordinatesOfMatrix] at h
  have he : (∑ a, unitarySourceRotation U a u • matrixDirection (matrixDriver N a)) = A :=
    ((matrixDriver N).sum_comp (fun a : MatrixDriver N => coordinatesOfMatrix A a • matrixDirection a)).trans h
  change F (c • (M * matrixDirection (matrixDriver N u))) =
    ∑ a, unitarySourceRotation U a u • (c • (F M * matrixDirection (matrixDriver N a)))
  rw [map_smul, map_mul]
  change c • (F M * A) = _
  rw [← he, Matrix.mul_sum, Finset.smul_sum]
  simp only [Matrix.mul_smul, smul_smul, mul_comm c]

set_option backward.isDefEq.respectTransparency false in
/-- Conjugating the forward solution gives the actual right-multiplicative
SDE on the rotated Brownian basis. -/
noncomputable def MatrixForwardSolution.unitaryConjugate
    {D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P} {c ν : ℝ}
    (S : MatrixForwardSolution D c ν) (U : Matrix.unitaryGroup (Fin N) ℂ)
    (hPath : iIndepFun (fun u ω t => D.B u t ω) P)
    (hJoint : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω u => D.B u t ω - D.B u s ω) inferInstance) (D.filtration s) P) :
    MatrixForwardSolution (unitaryRotatedSourceBrownianBasis D U hPath hJoint) c ν := by
  let E := unitaryRotatedSourceBrownianBasis D U hPath hJoint
  let F := conjugateMatrixCLM U
  let X (t : ℝ≥0) (ω : Ω) := F (S.M t ω)
  have hXa : StronglyAdapted D.filtration X := fun t => F.continuous.comp_stronglyMeasurable (S.adapted t)
  have hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω) := S.continuous.mono fun _ hc => F.continuous.comp hc
  refine ⟨X, hXa, hXc, ?_, ?_⟩
  · filter_upwards [S.initial] with ω hω
    change F (S.M 0 ω) = 1
    rw [hω]
    exact map_one (Unitary.conjStarAlgAut ℝ (ComplexMatrix N) U)
  · intro r i j T
    let σ (u : MatrixDriverIndex N) (t : ℝ≥0) (ω : Ω) := forwardMatrixNoise c u (S.M t ω)
    have hσa (u : MatrixDriverIndex N) : StronglyAdapted D.filtration (σ u) :=
      fun t => (continuous_forwardMatrixNoise c u).comp_stronglyMeasurable (S.adapted t)
    have hσc (u : MatrixDriverIndex N) : ∀ᵐ ω ∂P, Continuous (fun t => σ u t ω) :=
      S.continuous.mono fun _ hc => (continuous_forwardMatrixNoise c u).comp hc
    have hM : MatrixItoResidual D S.M (fun t ω => ν • S.M t ω) σ :=
      ⟨S.adapted, S.continuous, S.continuous.mono fun _ hc => hc.const_smul ν,
        hσa, hσc, S.equation⟩
    let L := (coordinateMap (i,j,r)).comp F
    let K (a : MatrixDriverIndex N) := matrixEntryCoordinate
      (fun t ω => forwardMatrixNoise c a (X t ω)) r i j
    have hKa (a : MatrixDriverIndex N) : StronglyAdapted D.filtration (K a) :=
      matrixEntryCoordinate_adapted _ _ (fun t =>
        (continuous_forwardMatrixNoise c a).comp_stronglyMeasurable (hXa t)) r i j
    have hKc (a : MatrixDriverIndex N) : ∀ᵐ ω ∂P, Continuous (fun t => K a t ω) :=
      matrixEntryCoordinate_continuous _ (hXc.mono fun _ hc =>
        (continuous_forwardMatrixNoise c a).comp hc) r i j
    let G (u a : MatrixDriverIndex N) (t : ℝ≥0) (ω : Ω) :=
      K a t ω * unitarySourceRotation U a u
    have hGa u (a : MatrixDriverIndex N) : StronglyAdapted D.filtration (G u a) :=
      fun t => (hKa a t).mul stronglyMeasurable_const
    have hGc u (a : MatrixDriverIndex N) : ∀ᵐ ω ∂P, Continuous (fun t => G u a t ω) :=
      (hKc a).mono fun _ hc => hc.mul continuous_const
    let J u a := continuousLocalIto (D.brownian u) D.filtration (D.adapted u) (D.independent u)
      (G u a) (hGa u a) (hGc u a)
    have hRot (a : MatrixDriverIndex N) := continuousLocalIto_unitaryRotated D U hPath hJoint
      a (K a) (hKa a) (hKc a)
    have hσLinear (u : MatrixDriverIndex N) :
        (fun t ω => L (σ u t ω)) = finiteLinearProcess (fun _ => (1 : ℝ)) (G u) := by
      funext t ω
      change coordinateMap (i,j,r) (F (forwardMatrixNoise c u (S.M t ω))) = _
      rw [forwardMatrixNoise_conjugate, map_sum]
      simp only [map_smul, smul_eq_mul, finiteLinearProcess, one_mul]
      apply Finset.sum_congr rfl
      intro a _
      change unitarySourceRotation U a u * K a t ω = K a t ω * unitarySourceRotation U a u
      exact mul_comm _ _
    have hJL (u : MatrixDriverIndex N) :=
      continuousLocalIto_finite_linear (D.brownian u) D.filtration (D.adapted u) (D.independent u)
        (fun _ : MatrixDriverIndex N => (1 : ℝ)) (G u) (hGa u) (hGc u)
    have hEq (u : MatrixDriverIndex N) := continuousLocalIto_eq_of_integrand_eq (D.brownian u)
      D.filtration (D.adapted u) (D.independent u) (fun t ω => L (σ u t ω))
      (finiteLinearProcess (fun _ => (1 : ℝ)) (G u))
      (fun t => L.continuous.comp_stronglyMeasurable (hσa u t))
      (finiteLinearProcess_adapted _ _ _ (hGa u))
      ((hσc u).mono fun _ hc => L.continuous.comp hc)
      (finiteLinearProcess_continuous _ _ (hGc u)) (hσLinear u)
    filter_upwards [hM.linearCoordinate L T, ae_all_iff.mpr hRot, ae_all_iff.mpr hJL]
      with ω hω hρω hJω
    have hDr (t : ℝ≥0) : L (ν • S.M t ω) =
        matrixEntryCoordinate (fun s w => ν • X s w) r i j t ω := by
      change coordinateMap (i,j,r) (F (ν • S.M t ω)) = coordinateMap (i,j,r) (ν • X t ω)
      rw [map_smul]
    have hL (t : ℝ≥0) : L (S.M t ω) = matrixEntryCoordinate X r i j t ω := rfl
    simp only [hDr, hL] at hω
    rw [hω]
    unfold coordinateItoSum
    calc
      _ = ∑ u, ∑ a, J u a T ω := by
        apply Finset.sum_congr rfl
        intro u _
        exact (congrFun (congrFun (hEq u) T) ω).trans (by simpa only [one_mul] using hJω u T)
      _ = ∑ a, ∑ u, J u a T ω := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        exact (hρω a T).symm

/-- Unitary conjugation preserves the law of the whole actual forward path. -/
theorem MatrixForwardSolution.unitary_identDistrib
    {D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P} {c ν : ℝ}
    (S : MatrixForwardSolution D c ν) (U : Matrix.unitaryGroup (Fin N) ℂ)
    (hPath : iIndepFun (fun u ω t => D.B u t ω) P)
    (hJoint : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω u => D.B u t ω - D.B u s ω) inferInstance) (D.filtration s) P) :
    IdentDistrib (fun ω t => (U : ComplexMatrix N) * S.M t ω * (U : ComplexMatrix N)ᴴ)
      (fun ω t => S.M t ω) P P :=
  (S.unitaryConjugate U hPath hJoint).path_identDistrib S
    (unitaryRotatedSourceBrownianBasis_pathIndependent D U hPath hJoint) hPath


open CauchyMoments (hermitianConjugate)

private noncomputable def affinePathOfForward (H₀ : Hermitian N)
    (p : ℝ≥0 → ComplexMatrix N) (t : ℝ≥0) : ComplexMatrix N :=
  let a := matrixParametersAt t p
  a.1 * ((H₀ : ComplexMatrix N) + (a.2.val : ComplexMatrix N)) * a.1ᴴ

private theorem measurable_affinePathOfForward (H₀ : Hermitian N) :
    Measurable (affinePathOfForward H₀) := by
  apply Measurable.of_eval
  intro t
  have hk : Continuous (fun a : PositiveMatrixAffineParameters N => a.1) := continuous_fst
  have hc : Continuous (fun a : PositiveMatrixAffineParameters N => (a.2.val : ComplexMatrix N)) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
  exact ((hk.matrix_mul (continuous_const.add hc)).matrix_mul hk.matrix_conjTranspose).measurable.comp
    (measurable_matrixParametersAt t)

omit [MeasurableSpace Ω] in
private theorem affinePathOfForward_eq (H₀ : Hermitian N) (M : ℝ≥0 → Ω → ComplexMatrix N)
    (ω : Ω) (hM : Continuous (fun t => M t ω)) (hu : ∀ t, IsUnit (M t ω)) (t : ℝ≥0) :
    affinePathOfForward H₀ (fun s => M s ω) t =
      matrixAffineRepresentation M (fun s w => (M s w)⁻¹) H₀ t ω := by
  dsimp only [affinePathOfForward, matrixAffineRepresentation]
  rw [matrixParametersAt_offset_eq_integral _ hM hu]
  rfl

omit [MeasurableSpace Ω] in
private theorem matrixAffineRepresentation_conjugate (U : Matrix.unitaryGroup (Fin N) ℂ)
    (M : ℝ≥0 → Ω → ComplexMatrix N) (H₀ : Hermitian N)
    (ω : Ω) (hM : Continuous (fun t => M t ω)) (t : ℝ≥0) :
    matrixAffineRepresentation (fun s w => conjugateMatrixCLM U (M s w))
      (fun s w => (conjugateMatrixCLM U (M s w))⁻¹) (hermitianConjugate U H₀) t ω =
      conjugateMatrixCLM U (matrixAffineRepresentation M (fun s w => (M s w)⁻¹) H₀ t ω) := by
  let F := Unitary.conjStarAlgAut ℝ (ComplexMatrix N) U
  let f (r : ℝ) := M r.toNNReal ω * (M r.toNNReal ω)ᴴ
  have hI : IntegrableOn f (Ioc (0 : ℝ) (t : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mp
      (((hM.mul hM.matrix_conjTranspose).comp continuous_real_toNNReal).intervalIntegrable _ _)
  have hGram : (∫ r in Ioc (0 : ℝ) (t : ℝ),
      F (M r.toNNReal ω) * (F (M r.toNNReal ω))ᴴ) =
      F (∫ r in Ioc (0 : ℝ) (t : ℝ), f r) := by
    calc
      _ = ∫ r in Ioc (0 : ℝ) (t : ℝ), F (f r) := by
        apply integral_congr_ae
        filter_upwards with r
        simp only [f, ← star_eq_conjTranspose, map_mul, map_star]
      _ = _ := (conjugateMatrixCLM U).integral_comp_comm hI
  have hInv (A : ComplexMatrix N) : F A⁻¹ = (F A)⁻¹ := by
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    exact map_ringInverse F A
  unfold matrixAffineRepresentation
  change (F (M t ω))⁻¹ * (F (H₀ : ComplexMatrix N) + (1 / 2 : ℝ) •
    ∫ r in Ioc (0 : ℝ) (t : ℝ), F (M r.toNNReal ω) * (F (M r.toNNReal ω))ᴴ) *
    ((F (M t ω))⁻¹)ᴴ =
    F ((M t ω)⁻¹ * ((H₀ : ComplexMatrix N) + (1 / 2 : ℝ) •
      ∫ r in Ioc (0 : ℝ) (t : ℝ), f r) * ((M t ω)⁻¹)ᴴ)
  rw [hGram]
  simp only [← star_eq_conjTranspose, map_mul, map_add, map_smul, map_star, hInv]


/-- Whole-path unitary equivariance of the actual Hermitian diffusion,
expressed in ambient complex coordinates. -/
theorem MatrixSDESolution.unitary_identDistrib_coe
    {D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P}
    {η : ℝ} {H₀ : Hermitian N} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (X : MatrixSDESolution D η H₀) (Y : MatrixSDESolution D η (hermitianConjugate U H₀))
    (hPath : iIndepFun (fun u ω t => D.B u t ω) P)
    (hJoint : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω u => D.B u t ω - D.B u s ω) inferInstance) (D.filtration s) P) :
    IdentDistrib (fun ω t => (hermitianConjugate U (X.matrix t ω) : ComplexMatrix N))
      (fun ω t => (Y.matrix t ω : ComplexMatrix N)) P P := by
  obtain ⟨S⟩ := exists_matrixMultiplicativeSolution D (-1 / 2) ((η + (N : ℝ)) / 4)
  let p (ω : Ω) (t : ℝ≥0) := S.forward t ω
  let pU (ω : Ω) (t : ℝ≥0) := conjugateMatrixCLM U (S.forward t ω)
  have hp : IdentDistrib pU p P P :=
    S.asForwardSolution.unitary_identDistrib U hPath hJoint
  let g := affinePathOfForward (hermitianConjugate U H₀)
  have hg := hp.comp (measurable_affinePathOfForward (hermitianConjugate U H₀))
  have hleft : g ∘ pU =ᵐ[P] fun ω t => (hermitianConjugate U (X.matrix t ω) : ComplexMatrix N) := by
    filter_upwards [matrixSDESolution_eq_affineRepresentation X S,
      S.forward_continuous, S.inverse_eq_inv] with ω hω hc hu
    funext t
    change affinePathOfForward (hermitianConjugate U H₀)
      (fun s => conjugateMatrixCLM U (S.forward s ω)) t = _
    have hcu : Continuous (fun s => conjugateMatrixCLM U (S.forward s ω)) :=
      (conjugateMatrixCLM U).continuous.comp hc
    have hunit (s : ℝ≥0) : IsUnit (conjugateMatrixCLM U (S.forward s ω)) :=
      (hu s).1.map (Unitary.conjStarAlgAut ℝ (ComplexMatrix N) U)
    rw [affinePathOfForward_eq _ (fun s w => conjugateMatrixCLM U (S.forward s w)) ω hcu hunit,
      matrixAffineRepresentation_conjugate U S.forward H₀ ω hc t, ← hω t]
    rfl
  have hright : g ∘ p =ᵐ[P] fun ω t => (Y.matrix t ω : ComplexMatrix N) := by
    filter_upwards [matrixSDESolution_eq_affineRepresentation Y S,
      S.forward_continuous, S.inverse_eq_inv] with ω hω hc hu
    funext t
    change affinePathOfForward (hermitianConjugate U H₀) (fun s => S.forward s ω) t = _
    rw [affinePathOfForward_eq _ S.forward ω hc (fun s => (hu s).1)]
    exact (hω t).symm
  exact (IdentDistrib.of_ae_eq hg.aemeasurable_fst hleft).symm.trans
    (hg.trans (IdentDistrib.of_ae_eq hg.aemeasurable_snd hright))

/-- Whole-path unitary equivariance on the Hermitian state space. -/
theorem MatrixSDESolution.unitary_identDistrib
    {D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P}
    {η : ℝ} {H₀ : Hermitian N} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (X : MatrixSDESolution D η H₀) (Y : MatrixSDESolution D η (hermitianConjugate U H₀))
    (hPath : iIndepFun (fun u ω t => D.B u t ω) P)
    (hJoint : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω u => D.B u t ω - D.B u s ω) inferInstance) (D.filtration s) P) :
    IdentDistrib (fun ω t => hermitianConjugate U (X.matrix t ω)) (fun ω t => Y.matrix t ω) P P := by
  let : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num : (2 : ℝ) ≠ 0)
  let F : ComplexMatrix N →L[ℝ] Hermitian N := (selfAdjointPart ℝ).toContinuousLinearMap
  have hF (h : Hermitian N) : F (h : ComplexMatrix N) = h :=
    h.property.selfAdjointPart_apply ℝ
  let f (p : ℝ≥0 → ComplexMatrix N) (t : ℝ≥0) := F (p t)
  have hf : Measurable f := Measurable.of_eval fun t =>
    F.continuous.measurable.comp (measurable_pi_apply t)
  simpa only [Function.comp_def, f, hF] using (MatrixSDESolution.unitary_identDistrib_coe U X Y hPath hJoint).comp hf

/-- On the common natural filtration, jointly independent source drivers
supply unitary equivariance without any further filtration hypothesis. -/
theorem MatrixSDESolution.unitary_identDistrib_natural
    (B : MatrixDriverIndex N → ℝ≥0 → Ω → ℝ)
    (hB : ∀ u, IsBrownianReal (B u) P) (mB : ∀ u t, Measurable (B u t))
    (hPath : iIndepFun (fun u ω t => B u t ω) P)
    {η : ℝ} {H₀ : Hermitian N} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (X : MatrixSDESolution (naturalFiniteSourceBrownianBasis B hB mB hPath) η H₀)
    (Y : MatrixSDESolution (naturalFiniteSourceBrownianBasis B hB mB hPath) η (hermitianConjugate U H₀)) :
    IdentDistrib (fun ω t => hermitianConjugate U (X.matrix t ω)) (fun ω t => Y.matrix t ω) P P :=
  MatrixSDESolution.unitary_identDistrib U X Y hPath (fun _ _ hst =>
    vector_increment_indep_past (fun u => (hB u).toIsPreBrownianReal) mB hPath hst)

/-- The explicitly constructed source probability space supplies all the
Brownian hypotheses for the unitary equivariance of (74). -/
theorem MatrixSDESolution.unitary_identDistrib_faithful
    {η : ℝ} {H₀ : Hermitian N} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (X : MatrixSDESolution (faithfulFilteredBrownianBasis (Fintype.card (MatrixDriver N))) η H₀)
    (Y : MatrixSDESolution (faithfulFilteredBrownianBasis (Fintype.card (MatrixDriver N))) η
      (hermitianConjugate U H₀)) :
    IdentDistrib (fun ω t => hermitianConjugate U (X.matrix t ω)) (fun ω t => Y.matrix t ω)
      (faithfulBrownianMeasure (Fintype.card (MatrixDriver N)))
      (faithfulBrownianMeasure (Fintype.card (MatrixDriver N))) := by
  let d := Fintype.card (MatrixDriver N)
  have hm : Measurable (fun ω t => ScalarBrownianConstruction.process t ω) :=
    Measurable.of_eval ScalarBrownianConstruction.measurable_process
  exact MatrixSDESolution.unitary_identDistrib U X Y
    (iIndepFun_pi (fun _ : Fin d => hm.aemeasurable))
    (FiniteProductBrownianBasis.increments_independent d
      ScalarBrownianConstruction.isBrownianReal_process ScalarBrownianConstruction.measurable_process)

end ISDE.Finite
