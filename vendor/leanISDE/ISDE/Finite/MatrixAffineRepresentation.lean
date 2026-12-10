import ISDE.Finite.MatrixMultiplicativeHalf
import MatrixBougerol.MatrixInfiniteTimePrimitive
import MatrixBougerol.MatrixProcessAdjoint

/-! The affine expression in (87) of arXiv:2408.00717v2, with an
adapted time primitive agreeing with the displayed integral on the
event of continuous multiplicative paths. -/

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology Matrix.Norms.L2Operator

namespace ISDE.Finite

open LaguerreGeneral.Internal
open MatrixBougerol.MultiplicativeCoordinates
open MatrixBougerol.JointSourceMatrices (continuous_matrixOfCoordinates)
open MatrixBougerol.MatrixInfiniteTimePrimitive (coordinateMap)
open MatrixBougerol.MatrixItoProduct MatrixBougerol.ComplexItoProduct
open MatrixBougerol.MatrixProcessItoProduct MatrixBougerol.MatrixProcessAdjoint
open MatrixBougerol.VariationIto (coordinateItoSum coordinateItoSum_congr)
open MatrixBougerol.DeterministicExponentialIto (continuousLocalIto_of_zero)
open MatrixBougerol.ContinuousLocalItoLinearity MatrixBougerol.FiniteLinearItoAssembly
open MatrixBougerol.ContinuousMatrixItoProduct (continuousLocalIto_eq_of_integrand_eq)

variable {N : ℕ} {Ω : Type*}

/-- The ordinary Lebesgue-time matrix formula (87). -/
noncomputable def matrixAffineRepresentation
    (M K : ℝ≥0 → Ω → ComplexMatrix N) (H₀ : Hermitian N) (t : ℝ≥0) (ω : Ω) :
    ComplexMatrix N :=
  K t ω * ((H₀ : ComplexMatrix N) + (1 / 2 : ℝ) •
    ∫ r in Ioc (0 : ℝ) (t : ℝ), M r.toNNReal ω * (M r.toNNReal ω)ᴴ) * (K t ω)ᴴ

/-- The adapted entrywise primitive of the Gram matrix process. -/
noncomputable def matrixGramPrimitive
    (M : ℝ≥0 → Ω → ComplexMatrix N) (t : ℝ≥0) (ω : Ω) : ComplexMatrix N :=
  matrixOfCoordinates fun c : MatrixDriver N =>
    adaptedTimePrimitive (fun v w => coordinatesOfMatrix (M v w * (M v w)ᴴ) c) t ω

private noncomputable def matrixAffineCenter
    (M : ℝ≥0 → Ω → ComplexMatrix N) (H₀ : Hermitian N) (t : ℝ≥0) (ω : Ω) :
    ComplexMatrix N :=
  (H₀ : ComplexMatrix N) + (1 / 2 : ℝ) • matrixGramPrimitive M t ω

/-- An adapted realization of the pathwise formula (87). -/
noncomputable def matrixAffineProcess
    (M K : ℝ≥0 → Ω → ComplexMatrix N) (H₀ : Hermitian N) (t : ℝ≥0) (ω : Ω) :
    ComplexMatrix N :=
  K t ω * matrixAffineCenter M H₀ t ω * (K t ω)ᴴ

variable [MeasurableSpace Ω] {P : Measure Ω}

theorem matrixGramPrimitive_adapted (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (M : ℝ≥0 → Ω → ComplexMatrix N) (hMa : StronglyAdapted ℱ M) :
    StronglyAdapted ℱ (matrixGramPrimitive M) := by
  intro t
  apply continuous_matrixOfCoordinates.comp_stronglyMeasurable
  let : MeasurableSpace Ω := ℱ t
  apply Measurable.stronglyMeasurable
  apply measurable_pi_iff.mpr
  intro c
  exact (adaptedTimePrimitive_stronglyAdapted ℱ _
    (fun v => (coordinateMap c).continuous.comp_stronglyMeasurable
      ((hMa v).mul ((continuous_id.matrix_conjTranspose :
        Continuous (fun A : ComplexMatrix N => Aᴴ)).comp_stronglyMeasurable (hMa v)))) t).measurable

theorem matrixGramPrimitive_continuous (M : ℝ≥0 → Ω → ComplexMatrix N)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) :
    ∀ᵐ ω ∂P, Continuous (fun t => matrixGramPrimitive M t ω) := by
  have hc (c : MatrixDriver N) :
      ∀ᵐ ω ∂P, Continuous (fun t => coordinatesOfMatrix (M t ω * (M t ω)ᴴ) c) :=
    hMc.mono fun _ h => (coordinateMap c).continuous.comp (h.mul h.matrix_conjTranspose)
  filter_upwards [ae_all_iff.mpr fun c => (adaptedTimePrimitive_spec P _ (hc c)).2] with ω hω
  exact continuous_matrixOfCoordinates.comp (continuous_pi hω)

omit [MeasurableSpace Ω] in
theorem matrixGramPrimitive_eq_integral_of_continuous (M : ℝ≥0 → Ω → ComplexMatrix N)
    (ω : Ω) (hω : Continuous (fun t => M t ω)) (t : ℝ≥0) :
    matrixGramPrimitive M t ω =
      ∫ r in Ioc (0 : ℝ) (t : ℝ), M r.toNNReal ω * (M r.toNNReal ω)ᴴ := by
  have hM := hω.mul hω.matrix_conjTranspose
  have hI : IntegrableOn (fun r : ℝ => M r.toNNReal ω * (M r.toNNReal ω)ᴴ)
      (Ioc (0 : ℝ) (t : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mp
      ((hM.comp continuous_real_toNNReal).intervalIntegrable _ _)
  apply (show Function.Injective (coordinatesOfMatrix (n := Fin N)) from
    (show Function.LeftInverse matrixOfCoordinates coordinatesOfMatrix from
      matrixOfCoordinates_coordinatesOfMatrix).injective)
  unfold matrixGramPrimitive
  rw [coordinatesOfMatrix_matrixOfCoordinates]
  funext c
  have hc := adaptedTimePrimitive_eq_integral
    (fun v w => coordinatesOfMatrix (M v w * (M v w)ᴴ) c) ω
    ((coordinateMap c).continuous.comp hM) t
  exact hc.trans ((coordinateMap c).integral_comp_comm hI)

theorem matrixGramPrimitive_eq_integral (M : ℝ≥0 → Ω → ComplexMatrix N)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) :
    ∀ᵐ ω ∂P, ∀ t, matrixGramPrimitive M t ω =
      ∫ r in Ioc (0 : ℝ) (t : ℝ), M r.toNNReal ω * (M r.toNNReal ω)ᴴ :=
  hMc.mono fun ω hω t => matrixGramPrimitive_eq_integral_of_continuous M ω hω t

theorem matrixAffineProcess_adapted (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (M K : ℝ≥0 → Ω → ComplexMatrix N) (H₀ : Hermitian N)
    (hMa : StronglyAdapted ℱ M) (hKa : StronglyAdapted ℱ K) :
    StronglyAdapted ℱ (matrixAffineProcess M K H₀) := by
  intro t
  have hCa : StronglyMeasurable[ℱ t] (matrixAffineCenter M H₀ t) :=
    stronglyMeasurable_const.add
      ((matrixGramPrimitive_adapted ℱ M hMa t).const_smul (1 / 2 : ℝ))
  exact ((hKa t).mul hCa).mul (adjoint_adapted ℱ K hKa t)

theorem matrixAffineProcess_continuous (M K : ℝ≥0 → Ω → ComplexMatrix N) (H₀ : Hermitian N)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω)) :
    ∀ᵐ ω ∂P, Continuous (fun t => matrixAffineProcess M K H₀ t ω) := by
  filter_upwards [matrixGramPrimitive_continuous M hMc, hKc] with ω hC hK
  exact (hK.mul (continuous_const.add (hC.const_smul (1 / 2 : ℝ)))).mul hK.matrix_conjTranspose

/-- The adapted realization agrees with the paper's literal expression
simultaneously for every time almost surely. -/
theorem matrixAffineProcess_eq_representation
    (M K : ℝ≥0 → Ω → ComplexMatrix N) (H₀ : Hermitian N)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) :
    ∀ᵐ ω ∂P, ∀ t, matrixAffineProcess M K H₀ t ω = matrixAffineRepresentation M K H₀ t ω := by
  filter_upwards [matrixGramPrimitive_eq_integral M hMc] with ω hω
  intro t
  unfold matrixAffineProcess matrixAffineCenter matrixAffineRepresentation
  rw [hω t]

variable [IsProbabilityMeasure P]

structure MatrixItoResidual
    (D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P)
    (X a : ℝ≥0 → Ω → ComplexMatrix N)
    (σ : MatrixDriverIndex N → ℝ≥0 → Ω → ComplexMatrix N) : Prop where
  adapted : StronglyAdapted D.filtration X
  continuous : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)
  driftContinuous : ∀ᵐ ω ∂P, Continuous (fun t => a t ω)
  noiseAdapted : ∀ u, StronglyAdapted D.filtration (σ u)
  noiseContinuous : ∀ u, ∀ᵐ ω ∂P, Continuous (fun t => σ u t ω)
  equation : ∀ (r : Bool) (i j : Fin N) (T : ℝ≥0),
    (fun ω => matrixEntryCoordinate X r i j T ω - matrixEntryCoordinate X r i j 0 ω -
      ∫ v in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate a r i j v.toNNReal ω) =ᵐ[P]
    coordinateItoSum D.brownian D.filtration D.adapted D.independent σ
      noiseAdapted noiseContinuous r i j T

variable {D : SourceBrownianBasis (Fintype.card (MatrixDriver N)) Ω P}

set_option backward.isDefEq.respectTransparency false in
private theorem MatrixItoResidual.mul
    {X a Y b : ℝ≥0 → Ω → ComplexMatrix N} {σ τ : MatrixDriverIndex N → ℝ≥0 → Ω → ComplexMatrix N}
    (hX : MatrixItoResidual D X a σ) (hY : MatrixItoResidual D Y b τ) :
    MatrixItoResidual D (fun t ω => X t ω * Y t ω)
      (fun t ω => X t ω * b t ω + a t ω * Y t ω + ∑ u, σ u t ω * τ u t ω)
      (fun u t ω => X t ω * τ u t ω + σ u t ω * Y t ω) := by
  refine ⟨fun t => (hX.adapted t).mul (hY.adapted t), ?_, ?_,
    fun u t => ((hX.adapted t).mul (hY.noiseAdapted u t)).add
      ((hX.noiseAdapted u t).mul (hY.adapted t)), ?_, ?_⟩
  · filter_upwards [hX.continuous, hY.continuous] with ω hx hy
    exact hx.mul hy
  · filter_upwards [hX.continuous, hY.continuous, hX.driftContinuous, hY.driftContinuous,
      ae_all_iff.mpr hX.noiseContinuous, ae_all_iff.mpr hY.noiseContinuous] with ω hx hy ha hb hs ht
    exact ((hx.mul hb).add (ha.mul hy)).add
      (continuous_finsetSum _ fun u _ => (hs u).mul (ht u))
  · intro u
    filter_upwards [hX.continuous, hY.continuous, hX.noiseContinuous u, hY.noiseContinuous u]
      with ω hx hy hs ht
    exact (hx.mul ht).add (hs.mul hy)
  · intro r i j T
    have hp := matrix_process_product_ito D.B D.brownian D.filtration D.adapted D.independent
      D.cross D.joint X a Y b
      (matrixEntryCoordinate_adapted _ X hX.adapted)
      (matrixEntryCoordinate_adapted _ Y hY.adapted)
      (matrixEntryCoordinate_continuous X hX.continuous)
      (matrixEntryCoordinate_continuous Y hY.continuous)
      (matrixEntryCoordinate_continuous a hX.driftContinuous)
      (matrixEntryCoordinate_continuous b hY.driftContinuous)
      σ τ
      (fun u => matrixEntryCoordinate_adapted _ _ (hX.noiseAdapted u))
      (fun u => matrixEntryCoordinate_adapted _ _ (hY.noiseAdapted u))
      (fun u => matrixEntryCoordinate_continuous _ (hX.noiseContinuous u))
      (fun u => matrixEntryCoordinate_continuous _ (hY.noiseContinuous u))
      hX.equation hY.equation
    filter_upwards [hp] with ω hω
    exact sub_eq_iff_eq_add'.mpr (hω T r i j)

private theorem MatrixItoResidual.adjoint
    {X a : ℝ≥0 → Ω → ComplexMatrix N} {σ : MatrixDriverIndex N → ℝ≥0 → Ω → ComplexMatrix N}
    (hX : MatrixItoResidual D X a σ) :
    MatrixItoResidual D (fun t ω => (X t ω)ᴴ) (fun t ω => (a t ω)ᴴ)
      (fun u t ω => (σ u t ω)ᴴ) :=
  ⟨adjoint_adapted _ _ hX.adapted, adjoint_continuous _ hX.continuous,
    adjoint_continuous _ hX.driftContinuous, fun u => adjoint_adapted _ _ (hX.noiseAdapted u),
    fun u => adjoint_continuous _ (hX.noiseContinuous u),
    matrix_adjoint_sde D.brownian D.filtration D.adapted D.independent
      σ hX.noiseAdapted hX.noiseContinuous X a hX.equation⟩

private theorem MatrixItoResidual.congrCoefficients
    {X a b : ℝ≥0 → Ω → ComplexMatrix N} {σ τ : MatrixDriverIndex N → ℝ≥0 → Ω → ComplexMatrix N}
    (hX : MatrixItoResidual D X a σ)
    (hbc : ∀ᵐ ω ∂P, Continuous (fun t => b t ω))
    (hτa : ∀ u, StronglyAdapted D.filtration (τ u))
    (hτc : ∀ u, ∀ᵐ ω ∂P, Continuous (fun t => τ u t ω))
    (hab : ∀ᵐ ω ∂P, ∀ t, a t ω = b t ω)
    (hστ : ∀ᵐ ω ∂P, ∀ t u, σ u t ω = τ u t ω) : MatrixItoResidual D X b τ := by
  refine ⟨hX.adapted, hX.continuous, hbc, hτa, hτc, fun r i j T => ?_⟩
  have hI := coordinateItoSum_congr D.brownian D.filtration D.adapted D.independent
    σ τ hX.noiseAdapted hτa hX.noiseContinuous hτc hστ
  filter_upwards [hX.equation r i j T, hI, hab] with ω hω hIω habω
  have hfun : (fun t : ℝ => matrixEntryCoordinate a r i j t.toNNReal ω) =
      fun t => matrixEntryCoordinate b r i j t.toNNReal ω := by
    funext t
    exact congrArg (fun A => if r then (A i j).im else (A i j).re) (habω t.toNNReal)
  rw [hfun, hIω T r i j] at hω
  exact hω

private theorem inverse_matrixItoResidual {ν scale : ℝ}
    (S : MatrixMultiplicativeSolution D scale ν) :
    MatrixItoResidual D S.inverse (S.drift false) (S.noise false) :=
  ⟨S.inverse_adapted, S.inverse_continuous, S.drift_continuous false, S.noise_adapted false,
    S.noise_continuous false, S.matrixEquation false⟩

omit [MeasurableSpace Ω] in
private theorem coordinate_add_scaled_primitive (M : ℝ≥0 → Ω → ComplexMatrix N)
    (H₀ : Hermitian N) (c : MatrixDriver N) (t : ℝ≥0) (ω : Ω) :
    coordinatesOfMatrix (matrixAffineCenter M H₀ t ω) c =
      coordinatesOfMatrix (H₀ : ComplexMatrix N) c +
      (1 / 2 : ℝ) * adaptedTimePrimitive
        (fun v w => coordinatesOfMatrix (M v w * (M v w)ᴴ) c) t ω := by
  change coordinateMap c ((H₀ : ComplexMatrix N) + (1 / 2 : ℝ) • matrixGramPrimitive M t ω) = _
  rw [map_add, map_smul, smul_eq_mul]
  change _ + (1 / 2 : ℝ) * coordinatesOfMatrix (matrixGramPrimitive M t ω) c = _
  unfold matrixGramPrimitive
  rw [coordinatesOfMatrix_matrixOfCoordinates]
  rfl

private theorem matrixAffineCenter_itoResidual (M : ℝ≥0 → Ω → ComplexMatrix N)
    (H₀ : Hermitian N) (hMa : StronglyAdapted D.filtration M)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) :
    MatrixItoResidual D (matrixAffineCenter M H₀)
      (fun t ω => (1 / 2 : ℝ) • (M t ω * (M t ω)ᴴ)) (fun _ _ _ => 0) := by
  refine ⟨fun t => stronglyMeasurable_const.add
    ((matrixGramPrimitive_adapted D.filtration M hMa t).const_smul (1 / 2 : ℝ)), ?_, ?_,
    fun _ _ => stronglyMeasurable_const, fun _ => Eventually.of_forall fun _ => continuous_const, ?_⟩
  · exact (matrixGramPrimitive_continuous M hMc).mono fun _ hc =>
      continuous_const.add (hc.const_smul (1 / 2 : ℝ))
  · exact hMc.mono fun _ hc => (hc.mul hc.matrix_conjTranspose).const_smul (1 / 2 : ℝ)
  · intro r i j T
    let c : MatrixDriver N := (i,j,r)
    have hzero (u : MatrixDriverIndex N) := continuousLocalIto_of_zero
      (D.brownian u) D.filtration (D.adapted u) (D.independent u)
      (matrixEntryCoordinate (fun _ (_ : Ω) => (0 : ComplexMatrix N)) r i j)
      (matrixEntryCoordinate_adapted _ _ (fun _ => stronglyMeasurable_const) r i j)
      (matrixEntryCoordinate_continuous _ (.of_forall fun _ => continuous_const) r i j)
      (fun _ _ => by cases r <;> rfl)
    filter_upwards [hMc, ae_all_iff.mpr hzero] with ω hω hzω
    unfold coordinateItoSum
    rw [Finset.sum_eq_zero (fun u _ => hzω u T)]
    have hcoord (A : ℝ≥0 → Ω → ComplexMatrix N) (t : ℝ≥0) :
        matrixEntryCoordinate A r i j t ω = coordinatesOfMatrix (A t ω) c := by
      cases r <;> rfl
    simp only [hcoord, coordinate_add_scaled_primitive, adaptedTimePrimitive_zero, Pi.zero_apply, mul_zero,
      add_zero, add_sub_cancel_left]
    rw [adaptedTimePrimitive_eq_integral
      (fun v w => coordinatesOfMatrix (M v w * (M v w)ᴴ) c) ω
      ((coordinateMap c).continuous.comp (hω.mul hω.matrix_conjTranspose)) T,
      ← integral_const_mul]
    apply sub_eq_zero.mpr
    congr 1
    funext v
    exact (map_smul (coordinateMap c) (1 / 2 : ℝ)
      (M v.toNNReal ω * (M v.toNNReal ω)ᴴ)).symm

private theorem half_adjoint_contraction (H : ComplexMatrix N) :
    (∑ u : MatrixDriverIndex N, ((1 / 2 : ℝ) • (matrixDirection (matrixDriver N u) * H)) *
      ((1 / 2 : ℝ) • (matrixDirection (matrixDriver N u))ᴴ)) =
      (Matrix.trace H / 2 : ℂ) • (1 : ComplexMatrix N) := by
  let f (u : MatrixDriver N) := ((1 / 2 : ℝ) • (matrixDirection u * H)) *
    ((1 / 2 : ℝ) • (matrixDirection u)ᴴ)
  calc
    _ = ∑ u : MatrixDriver N, f u := (matrixDriver N).sum_comp f
    _ = (1 / 2 * (1 / 2) : ℝ) • ∑ u : MatrixDriver N,
        matrixDirection u * H * (matrixDirection u)ᴴ := by
      simp only [f, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Finset.smul_sum]
    _ = _ := by
      rw [MatrixBougerol.NoiseAlgebra.sum_direction_mul_conjTranspose]
      ext i j
      simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
      push_cast
      ring

private theorem affine_congruence_gram (M K : ComplexMatrix N) (hKM : K * M = 1) :
    (K * (M * Mᴴ)) * Kᴴ = 1 := by
  calc
    _ = (K * M) * (K * M)ᴴ := by rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hKM, Matrix.conjTranspose_one, Matrix.one_mul]

private theorem affine_two_product_drift (ν : ℝ) (M K C : ComplexMatrix N) (hKM : K * M = 1) :
    ((K * C) * (((-ν) • K)ᴴ) +
      (K * ((1 / 2 : ℝ) • (M * Mᴴ)) + ((-ν) • K) * C) * Kᴴ +
      ∑ u : MatrixDriverIndex N,
        (((1 / 2 : ℝ) • (matrixDirection (matrixDriver N u) * K)) * C) *
          (((1 / 2 : ℝ) • (matrixDirection (matrixDriver N u) * K))ᴴ)) =
      (-2 * ν) • (K * C * Kᴴ) + (1 / 2 : ℝ) • (1 : ComplexMatrix N) +
        (Matrix.trace (K * C * Kᴴ) / 2 : ℂ) • (1 : ComplexMatrix N) := by
  have he (u : MatrixDriverIndex N) :
      (((1 / 2 : ℝ) • (matrixDirection (matrixDriver N u) * K)) * C) *
        (((1 / 2 : ℝ) • (matrixDirection (matrixDriver N u) * K))ᴴ) =
      ((1 / 2 : ℝ) • (matrixDirection (matrixDriver N u) * (K * C * Kᴴ))) *
        ((1 / 2 : ℝ) • (matrixDirection (matrixDriver N u))ᴴ) := by
    simp only [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_mul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, smul_smul]
  simp_rw [he]
  rw [half_adjoint_contraction]
  simp only [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.add_mul, affine_congruence_gram M K hKM]
  module

private theorem affine_two_product_noise (A K C : ComplexMatrix N) :
    (K * C) * (((1 / 2 : ℝ) • (A * K))ᴴ) +
      (((1 / 2 : ℝ) • (A * K)) * C) * Kᴴ =
      (1 / 2 : ℝ) • (A * (K * C * Kᴴ) + (K * C * Kᴴ) * Aᴴ) := by
  simp only [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_add, Matrix.mul_assoc]
  rw [add_comm]

private noncomputable def matrixAffineAmbientDrift (η : ℝ) (H : ComplexMatrix N) : ComplexMatrix N :=
  (-(η + (N : ℝ)) / 2) • H + (1 / 2 : ℝ) • (1 : ComplexMatrix N) +
    (Matrix.trace H / 2 : ℂ) • (1 : ComplexMatrix N)

private noncomputable def matrixAffineAmbientNoise (u : MatrixDriverIndex N)
    (H : ComplexMatrix N) : ComplexMatrix N :=
  (1 / 2 : ℝ) • (matrixDirection (matrixDriver N u) * H + H * (matrixDirection (matrixDriver N u))ᴴ)

private theorem continuous_matrixAffineAmbientDrift (η : ℝ) :
    Continuous (matrixAffineAmbientDrift (N := N) η) := by
  have ht : Continuous (Matrix.trace : ComplexMatrix N → ℂ) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
  exact ((continuous_id.const_smul (-(η + (N : ℝ)) / 2)).add continuous_const).add
    ((ht.div_const 2).smul continuous_const)

private theorem continuous_matrixAffineAmbientNoise (u : MatrixDriverIndex N) :
    Continuous (matrixAffineAmbientNoise u) :=
  ((continuous_const.matrix_mul continuous_id).add
    (continuous_id.matrix_mul continuous_const)).const_smul (1 / 2 : ℝ)

set_option backward.isDefEq.respectTransparency false in
private theorem matrixAffineProcess_ambientResidual (η : ℝ) (H₀ : Hermitian N)
    (S : MatrixMultiplicativeSolution D (-1 / 2) ((η + (N : ℝ)) / 4)) :
    MatrixItoResidual D (matrixAffineProcess S.forward S.inverse H₀)
      (fun t ω => matrixAffineAmbientDrift η (matrixAffineProcess S.forward S.inverse H₀ t ω))
      (fun u t ω => matrixAffineAmbientNoise u (matrixAffineProcess S.forward S.inverse H₀ t ω)) := by
  have hK := inverse_matrixItoResidual S
  have hC := matrixAffineCenter_itoResidual (D := D) S.forward H₀ S.forward_adapted S.forward_continuous
  have hA := (hK.mul hC).mul hK.adjoint
  have hσ (u : MatrixDriverIndex N) (t : ℝ≥0) (ω : Ω) :
      S.noise false u t ω = (1 / 2 : ℝ) • (matrixDirection (matrixDriver N u) * S.inverse t ω) := by
    simp only [S.noise_inverse, neg_div, neg_neg]
  refine hA.congrCoefficients
    (hA.continuous.mono fun _ hc => (continuous_matrixAffineAmbientDrift η).comp hc)
    (fun u t => (continuous_matrixAffineAmbientNoise u).comp_stronglyMeasurable (hA.adapted t))
    (fun u => hA.continuous.mono fun _ hc => (continuous_matrixAffineAmbientNoise u).comp hc) ?_ ?_
  · filter_upwards [S.forward_mul_inverse] with ω hω
    intro t
    have hKM : S.inverse t ω * S.forward t ω = 1 := mul_eq_one_comm.mp (hω t)
    simp only [Matrix.mul_zero, Finset.sum_const_zero, add_zero, zero_add,
      S.drift_inverse, hσ]
    rw [affine_two_product_drift _ _ _ _ hKM]
    unfold matrixAffineAmbientDrift matrixAffineProcess
    congr 3
    ring
  · exact Eventually.of_forall fun ω t u => by
      simp only [Matrix.mul_zero, zero_add, hσ]
      exact affine_two_product_noise _ _ _

private theorem scalarLinear_eq_sum_driverCoordinates (L : ComplexMatrix N →L[ℝ] ℝ)
    (A : ComplexMatrix N) :
    L A = ∑ c : MatrixDriver N, L (matrixDirection c) * coordinatesOfMatrix A c := by
  have h := sum_smul_matrixDirection (coordinatesOfMatrix A)
  change (∑ c : MatrixDriver N, coordinatesOfMatrix A c • matrixDirection c) =
    matrixOfCoordinates (coordinatesOfMatrix A) at h
  rw [matrixOfCoordinates_coordinatesOfMatrix] at h
  conv_lhs => rw [← h, map_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [map_smul, smul_eq_mul, mul_comm]

set_option backward.isDefEq.respectTransparency false in
theorem MatrixItoResidual.linearCoordinate
    {X a : ℝ≥0 → Ω → ComplexMatrix N} {σ : MatrixDriverIndex N → ℝ≥0 → Ω → ComplexMatrix N}
    (hX : MatrixItoResidual D X a σ) (L : ComplexMatrix N →L[ℝ] ℝ) (T : ℝ≥0) :
    (fun ω => L (X T ω) - L (X 0 ω) - ∫ v in Ioc (0 : ℝ) (T : ℝ), L (a v.toNNReal ω)) =ᵐ[P]
      fun ω => ∑ u : MatrixDriverIndex N, continuousLocalIto (D.brownian u) D.filtration
        (D.adapted u) (D.independent u) (fun t ω => L (σ u t ω))
        (fun t => L.continuous.comp_stronglyMeasurable (hX.noiseAdapted u t))
        ((hX.noiseContinuous u).mono fun _ hc => L.continuous.comp hc) T ω := by
  let w (c : MatrixDriver N) := L (matrixDirection c)
  let K u (c : MatrixDriver N) := matrixEntryCoordinate (σ u) c.2.2 c.1 c.2.1
  have hKa u (c : MatrixDriver N) : StronglyAdapted D.filtration (K u c) :=
    matrixEntryCoordinate_adapted _ _ (hX.noiseAdapted u) c.2.2 c.1 c.2.1
  have hKc u (c : MatrixDriver N) : ∀ᵐ ω ∂P, Continuous (fun t => K u c t ω) :=
    matrixEntryCoordinate_continuous _ (hX.noiseContinuous u) c.2.2 c.1 c.2.1
  let I u c := continuousLocalIto (D.brownian u) D.filtration (D.adapted u)
    (D.independent u) (K u c) (hKa u c) (hKc u c)
  have hI (u : MatrixDriverIndex N) :=
    continuousLocalIto_finite_linear (D.brownian u) D.filtration (D.adapted u)
      (D.independent u) w (K u) (hKa u) (hKc u)
  have heq (u : MatrixDriverIndex N) : (fun t ω => L (σ u t ω)) = finiteLinearProcess w (K u) := by
    funext t ω
    exact scalarLinear_eq_sum_driverCoordinates L (σ u t ω)
  have hLocal (u : MatrixDriverIndex N) := continuousLocalIto_eq_of_integrand_eq
    (D.brownian u) D.filtration (D.adapted u) (D.independent u)
    (fun t ω => L (σ u t ω)) (finiteLinearProcess w (K u))
    (fun t => L.continuous.comp_stronglyMeasurable (hX.noiseAdapted u t))
    (finiteLinearProcess_adapted D.filtration w (K u) (hKa u))
    ((hX.noiseContinuous u).mono fun _ hc => L.continuous.comp hc)
    (finiteLinearProcess_continuous w (K u) (hKc u)) (heq u)
  have hCoord (c : MatrixDriver N) := hX.equation c.2.2 c.1 c.2.1 T
  filter_upwards [hX.driftContinuous, ae_all_iff.mpr hCoord, ae_all_iff.mpr hI]
    with ω ha hω hi
  have hA (t : ℝ) : L (a t.toNNReal ω) = ∑ c : MatrixDriver N,
      w c * coordinatesOfMatrix (a t.toNNReal ω) c :=
    scalarLinear_eq_sum_driverCoordinates L (a t.toNNReal ω)
  have hint (c : MatrixDriver N) :
      IntegrableOn (fun t : ℝ => w c * coordinatesOfMatrix (a t.toNNReal ω) c)
        (Ioc (0 : ℝ) (T : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      ((continuous_const.mul (((coordinateMap c).continuous.comp ha).comp
        continuous_real_toNNReal)).intervalIntegrable _ _)
  simp only [scalarLinear_eq_sum_driverCoordinates L (X T ω),
    scalarLinear_eq_sum_driverCoordinates L (X 0 ω), hA]
  rw [integral_finsetSum _ (fun c _ => hint c)]
  calc
    _ = ∑ c : MatrixDriver N, w c * (coordinatesOfMatrix (X T ω) c - coordinatesOfMatrix (X 0 ω) c -
        ∫ v in Ioc (0 : ℝ) (T : ℝ), coordinatesOfMatrix (a v.toNNReal ω) c) := by
      simp only [mul_sub, Finset.sum_sub_distrib, integral_const_mul, w]
    _ = ∑ c : MatrixDriver N, w c * (∑ u : MatrixDriverIndex N, I u c T ω) := by
      apply Finset.sum_congr rfl
      intro c _
      exact congrArg (w c * ·) (hω c)
    _ = ∑ u : MatrixDriverIndex N, ∑ c : MatrixDriver N, w c * I u c T ω := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u _
      exact ((congrFun (congrFun (hLocal u) T) ω).trans (hi u T)).symm

private noncomputable def matrixAdjointCLM : ComplexMatrix N →L[ℝ] ComplexMatrix N :=
  (show ComplexMatrix N →ₗ[ℝ] ComplexMatrix N from
    { toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun r A => by rw [Matrix.conjTranspose_smul, star_trivial]; rfl
    }).toContinuousLinearMap

omit [MeasurableSpace Ω] in
private theorem isHermitian_matrixAffineRepresentation
    (M K : ℝ≥0 → Ω → ComplexMatrix N) (H₀ : Hermitian N) (ω : Ω)
    (hM : Continuous (fun t => M t ω)) (T : ℝ≥0) :
    (matrixAffineRepresentation M K H₀ T ω).IsHermitian := by
  let f (r : ℝ) := M r.toNNReal ω * (M r.toNNReal ω)ᴴ
  have hI : IntegrableOn f (Ioc (0 : ℝ) (T : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      (((hM.mul hM.matrix_conjTranspose).comp continuous_real_toNNReal).intervalIntegrable _ _)
  have hH : (∫ r in Ioc (0 : ℝ) (T : ℝ), f r).IsHermitian := by
    change matrixAdjointCLM (∫ r in Ioc (0 : ℝ) (T : ℝ), f r) = _
    rw [← matrixAdjointCLM.integral_comp_comm hI]
    exact integral_congr_ae (Eventually.of_forall fun r => by
      change (f r)ᴴ = f r
      simp [f, Matrix.conjTranspose_mul])
  exact Matrix.isHermitian_mul_mul_conjTranspose (K T ω)
    ((CauchyMoments.HermitianMatrix.isHermitian H₀).add
      (hH.smul (show IsSelfAdjoint (1 / 2 : ℝ) from rfl)))

private noncomputable def projectHermitian : ComplexMatrix N →L[ℝ] Hermitian N :=
  letI := invertibleOfNonzero (by norm_num : (2 : ℝ) ≠ 0)
  (selfAdjointPart ℝ).toContinuousLinearMap

private theorem projectHermitian_coe (H : Hermitian N) :
    projectHermitian (H : ComplexMatrix N) = H := by
  unfold projectHermitian
  exact H.property.selfAdjointPart_apply ℝ

private theorem coe_projectHermitian_of_isHermitian {H : ComplexMatrix N} (hH : H.IsHermitian) :
    (projectHermitian H : ComplexMatrix N) = H := by
  unfold projectHermitian
  exact hH.isSelfAdjoint.coe_selfAdjointPart_apply ℝ

private theorem matrixAffineAmbientDrift_coe (η : ℝ) (H : Hermitian N) :
    matrixAffineAmbientDrift η (H : ComplexMatrix N) = (matrixDrift η H : ComplexMatrix N) := by
  rw [matrixDrift_eq_source]
  ext i j
  simp only [matrixAffineAmbientDrift, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  push_cast
  ring

private theorem matrixAffineAmbientNoise_coe (u : MatrixDriverIndex N) (H : Hermitian N) :
    matrixAffineAmbientNoise u (H : ComplexMatrix N) =
      (matrixNoiseLinear (matrixDirection (matrixDriver N u)) H : ComplexMatrix N) :=
  (matrixNoiseLinear_coe _ H).symm

omit [IsProbabilityMeasure P] in
private theorem ae_forall_time_eq_of_continuous {X Y : ℝ≥0 → Ω → ℝ}
    (hX : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hY : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) (hEq : ∀ t, X t =ᵐ[P] Y t) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω := by
  let q := TopologicalSpace.denseSeq ℝ≥0
  have hq : DenseRange q := TopologicalSpace.denseRange_denseSeq ℝ≥0
  filter_upwards [hX, hY, ae_all_iff.mpr fun k => hEq (q k)] with ω hx hy hω
  exact congrFun (hq.equalizer hx hy (funext hω))

set_option backward.isDefEq.respectTransparency false in
/-- The affine formula (87) realizes the actual solution of (74) on the
original Brownian basis. The forward driver has scale `-1/2` on that basis
so that its inverse uses the positive half-noise coefficient in (74). -/
theorem exists_matrixSDESolution_eq_affineRepresentation (η : ℝ) (H₀ : Hermitian N)
    (S : MatrixMultiplicativeSolution D (-1 / 2) ((η + (N : ℝ)) / 4)) :
    ∃ Y : MatrixSDESolution D η H₀, ∀ᵐ ω ∂P, ∀ t,
      (Y.matrix t ω : ComplexMatrix N) = matrixAffineRepresentation S.forward S.inverse H₀ t ω := by
  let V := matrixAffineProcess S.forward S.inverse H₀
  let H (t : ℝ≥0) (ω : Ω) := projectHermitian (V t ω)
  have hR := matrixAffineProcess_eq_representation S.forward S.inverse H₀ S.forward_continuous
  have hHV : ∀ᵐ ω ∂P, ∀ t, (H t ω : ComplexMatrix N) = V t ω := by
    filter_upwards [hR, S.forward_continuous] with ω hω hc
    intro t
    change (projectHermitian (V t ω) : ComplexMatrix N) = _
    rw [show V t ω = _ from hω t]
    exact coe_projectHermitian_of_isHermitian
      (isHermitian_matrixAffineRepresentation S.forward S.inverse H₀ ω hc t)
  have hV := matrixAffineProcess_ambientResidual η H₀ S
  have hHa : StronglyAdapted D.filtration H := fun t =>
    projectHermitian.continuous.comp_stronglyMeasurable (hV.adapted t)
  have hHc : ∀ᵐ ω ∂P, Continuous (fun t => H t ω) :=
    hV.continuous.mono fun _ hc => projectHermitian.continuous.comp hc
  let b (t : ℝ≥0) (ω : Ω) := (matrixDrift η (H t ω) : ComplexMatrix N)
  let σ (u : MatrixDriverIndex N) (t : ℝ≥0) (ω : Ω) :=
    (matrixNoiseLinear (matrixDirection (matrixDriver N u)) (H t ω) : ComplexMatrix N)
  have hbco : Continuous (fun A : Hermitian N => (matrixDrift η A : ComplexMatrix N)) := by
    simp_rw [← matrixAffineAmbientDrift_coe]
    exact (continuous_matrixAffineAmbientDrift η).comp continuous_subtype_val
  have hσco (u : MatrixDriverIndex N) :
      Continuous (fun A : Hermitian N => (matrixNoiseLinear (matrixDirection (matrixDriver N u)) A :
        ComplexMatrix N)) := by
    simp_rw [← matrixAffineAmbientNoise_coe]
    exact (continuous_matrixAffineAmbientNoise u).comp continuous_subtype_val
  have hσa (u : MatrixDriverIndex N) : StronglyAdapted D.filtration (σ u) :=
    fun t => (hσco u).comp_stronglyMeasurable (hHa t)
  have hσc (u : MatrixDriverIndex N) : ∀ᵐ ω ∂P, Continuous (fun t => σ u t ω) :=
    hHc.mono fun _ hc => (hσco u).comp hc
  have hV' : MatrixItoResidual D V b σ :=
    hV.congrCoefficients (hHc.mono fun _ hc => hbco.comp hc) hσa hσc
      (hHV.mono fun ω hω t =>
        (congrArg (matrixAffineAmbientDrift η) (hω t).symm).trans
          (matrixAffineAmbientDrift_coe η (H t ω)))
      (hHV.mono fun ω hω t u =>
        (congrArg (matrixAffineAmbientNoise u) (hω t).symm).trans
          (matrixAffineAmbientNoise_coe u (H t ω)))
  let Z (t : ℝ≥0) (ω : Ω) := matrixCoordinates N (H t ω)
  have hZa : StronglyAdapted D.filtration Z := fun t =>
    (matrixCoordinates N).continuous.comp_stronglyMeasurable (hHa t)
  have hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω) :=
    hHc.mono fun _ hc => (matrixCoordinates N).continuous.comp hc
  have hZ0 : Z 0 =ᵐ[P] fun _ => matrixCoordinates N H₀ := by
    filter_upwards [hR, S.initial] with ω hω hS
    have hK : S.inverse 0 ω = 1 := hS false
    have hV0 : V 0 ω = (H₀ : ComplexMatrix N) := by
      rw [show V 0 ω = _ from hω 0, matrixAffineRepresentation, hK]
      simp
    change matrixCoordinates N (projectHermitian (V 0 ω)) = _
    rw [hV0, projectHermitian_coe]
  let L (i : MatrixCoordinate N) : ComplexMatrix N →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp ((matrixCoordinates N).toContinuousLinearMap.comp projectHermitian)
  have hLd (i : MatrixCoordinate N) (t : ℝ≥0) (ω : Ω) :
      L i (b t ω) = driftCoordinate η (Z t ω) i := by
    change matrixCoordinates N (projectHermitian (matrixDrift η (H t ω) : ComplexMatrix N)) i =
      matrixCoordinates N (matrixDrift η ((matrixCoordinates N).symm (matrixCoordinates N (H t ω)))) i
    rw [projectHermitian_coe, ContinuousLinearEquiv.symm_apply_apply]
  have hLσ (i : MatrixCoordinate N) (u : MatrixDriverIndex N) :
      (fun t ω => L i (σ u t ω)) = fun t ω => noiseCoordinate (Z t ω) i u := by
    funext t ω
    change matrixCoordinates N (projectHermitian
      (matrixNoiseLinear (matrixDirection (matrixDriver N u)) (H t ω) : ComplexMatrix N)) i =
        matrixCoordinates N (matrixNoiseLinear (matrixDirection (matrixDriver N u))
          ((matrixCoordinates N).symm (matrixCoordinates N (H t ω)))) i
    rw [projectHermitian_coe, ContinuousLinearEquiv.symm_apply_apply]
  let J (i : MatrixCoordinate N) (u : MatrixDriverIndex N) :=
    continuousLocalIto (D.brownian u) D.filtration (D.adapted u) (D.independent u)
      (fun t ω => noiseCoordinate (Z t ω) i u)
      (fun t => (continuous_noiseCoordinate i u).comp_stronglyMeasurable (hZa t))
      (hZc.mono fun _ hc => (continuous_noiseCoordinate i u).comp hc)
  let lhs (i : MatrixCoordinate N) (T : ℝ≥0) (ω : Ω) :=
    Z T ω i - Z 0 ω i - ∫ a in Ioc (0 : ℝ) (T : ℝ), driftCoordinate η (Z a.toNNReal ω) i
  let rhs (i : MatrixCoordinate N) (T : ℝ≥0) (ω : Ω) := ∑ u, J i u T ω
  have hFixed (i : MatrixCoordinate N) (T : ℝ≥0) : lhs i T =ᵐ[P] rhs i T := by
    have hEq (u : MatrixDriverIndex N) := continuousLocalIto_eq_of_integrand_eq
      (D.brownian u) D.filtration (D.adapted u) (D.independent u)
      (fun t ω => L i (σ u t ω)) (fun t ω => noiseCoordinate (Z t ω) i u)
      (fun t => (L i).continuous.comp_stronglyMeasurable (hσa u t))
      (fun t => (continuous_noiseCoordinate i u).comp_stronglyMeasurable (hZa t))
      ((hσc u).mono fun _ hc => (L i).continuous.comp hc)
      (hZc.mono fun _ hc => (continuous_noiseCoordinate i u).comp hc) (hLσ i u)
    filter_upwards [hV'.linearCoordinate (L i) T] with ω hω
    change _ = ∑ u, J i u T ω
    rw [← Finset.sum_congr rfl (fun u _ => congrFun (congrFun (hEq u) T) ω)]
    rw [show lhs i T ω = L i (V T ω) - L i (V 0 ω) -
        ∫ a in Ioc (0 : ℝ) (T : ℝ), L i (b a.toNNReal ω) by simp only [hLd]; rfl]
    exact hω
  have hAll (i : MatrixCoordinate N) : ∀ᵐ ω ∂P, ∀ t, lhs i t ω = rhs i t ω := by
    apply ae_forall_time_eq_of_continuous _ _ (hFixed i)
    · filter_upwards [hZc] with ω hc
      exact (((continuous_apply i).comp hc).sub continuous_const).sub
        (timeIntegralPrimitive_continuous _
          (fun s t => (((continuous_driftCoordinate η i).comp hc).comp
            continuous_real_toNNReal).intervalIntegrable s t))
    · have hc (u : MatrixDriverIndex N) : ∀ᵐ ω ∂P, Continuous (fun t => J i u t ω) :=
        (continuousLocalIto_spec (D.brownian u) D.filtration (D.adapted u) (D.independent u)
          _ _ _).2.1
      filter_upwards [ae_all_iff.mpr hc] with ω hω
      exact continuous_finsetSum _ fun u _ => hω u
  let Y : MatrixSDESolution D η H₀ := ⟨Z, hZa, hZc, hZ0, by
    filter_upwards [hZ0, ae_all_iff.mpr hAll] with ω h0 hω
    intro T i
    have hh := hω i T
    change Z T ω i - Z 0 ω i - _ = ∑ u, J i u T ω at hh
    change Z 0 ω = matrixCoordinates N H₀ at h0
    rw [h0] at hh
    exact (eq_add_of_sub_eq (sub_eq_iff_eq_add.mp hh)).trans (by ac_rfl)⟩
  refine ⟨Y, ?_⟩
  filter_upwards [hHV, hR] with ω hω hρω
  intro t
  change ((matrixCoordinates N).symm (matrixCoordinates N (H t ω)) : ComplexMatrix N) = _
  rw [ContinuousLinearEquiv.symm_apply_apply, hω t]
  exact hρω t

/-- Equation (87) holds for the unique solution of (74) on the original
Brownian basis, simultaneously for every nonnegative time almost surely. -/
theorem matrixSDESolution_eq_affineRepresentation {η : ℝ} {H₀ : Hermitian N}
    (X : MatrixSDESolution D η H₀)
    (S : MatrixMultiplicativeSolution D (-1 / 2) ((η + (N : ℝ)) / 4)) :
    ∀ᵐ ω ∂P, ∀ t, (X.matrix t ω : ComplexMatrix N) =
      matrixAffineRepresentation S.forward (fun u w => (S.forward u w)⁻¹) H₀ t ω := by
  obtain ⟨Y, hY⟩ := exists_matrixSDESolution_eq_affineRepresentation η H₀ S
  filter_upwards [matrixSDESolution_pathwise_unique X Y, hY, S.inverse_eq_inv] with ω hx hy hInv
  intro t
  rw [hx t, hy t, matrixAffineRepresentation, matrixAffineRepresentation, (hInv t).2]

end ISDE.Finite
