module

public import MatrixBougerol.MultiplicativeReversalItoAlgebra
public import MatrixBougerol.MultiplicativeRestartVersion
public import MatrixBougerol.MatrixStateCovariationZero

/-! Genuine nonsesquilinear matrix mesh covariation for the source
multiplicative SDE. The Brownian matrix's actual constant-coefficient integral
equation is proved by telescoping actual uniform Itô sums. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory Matrix.Norms.L2Operator
open LaguerreGeneral.Internal MatrixBougerol.MatrixItoProduct
open MatrixBougerol.MatrixProcessItoProduct MatrixBougerol.VariationIto
open MatrixBougerol.MatrixInitialCoefficientIto MatrixBougerol.MatrixInitialCoefficientItoSum
open MatrixBougerol.MultiplicativeReversalIto MatrixBougerol.MultiplicativeReversalItoLimits
open MatrixBougerol.MultiplicativeRestartShift MatrixBougerol.CanonicalItoTimeShift

namespace MatrixBougerol.MultiplicativeMeshCovariation

variable {Ω d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

omit [Fintype d] [DecidableEq d] in
lemma driverMatrix_adapted (B : ι → ℝ≥0 → Ω → ℝ) (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : ∀ a, StronglyAdapted ℱ (B a)) (D : ι → Matrix d d ℂ) :
    StronglyAdapted ℱ (driverMatrix D B) := by
  intro t
  change StronglyMeasurable[ℱ t] (fun ω => ∑ a, B a t ω • D a)
  exact Finset.stronglyMeasurable_fun_sum _ fun a _ => (hBa a t).smul
    (stronglyMeasurable_const : StronglyMeasurable[ℱ t] (fun _ : Ω => D a))

omit [Fintype d] [DecidableEq d] in
lemma constant_matrixItoLeftSum (B : ι → ℝ≥0 → Ω → ℝ) (D : ι → Matrix d d ℂ)
    (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    matrixItoLeftSum B (fun a _ _ => D a) T n ω = driverMatrix D B T ω - driverMatrix D B 0 ω := by
  simp only [matrixItoLeftSum, driverMatrix, ← Finset.sum_sub_distrib, ← sub_smul]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_smul]
  have he := Finset.sum_range_sub (fun k => B a (uniformItoTime T n k) ω) (n + 1)
  rw [he, uniformItoTime_last, uniformItoTime_zero]

/-- The literal Brownian matrix has its actual zero-drift canonical integral
residual, derived from genuine Itô sums rather than an assumed unit integral. -/
theorem driverMatrix_canonical_residual
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
    (D : ι → Matrix d d ℂ) (r : Bool) (i j : d) (T : ℝ≥0) :
    (fun ω => matrixEntryCoordinate (driverMatrix D B) r i j T ω -
      matrixEntryCoordinate (driverMatrix D B) r i j 0 ω -
      ∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate (fun _ _ => (0 : Matrix d d ℂ)) r i j u.toNNReal ω)
      =ᵐ[P] coordinateItoSum hB ℱ hBa hind (fun a _ _ => D a)
        (fun _ _ => stronglyMeasurable_const) (fun _ => Eventually.of_forall fun _ => continuous_const) r i j T := by
  have hs := matrixItoLeftSum_tendstoInMeasure B hB ℱ hBa hind (fun a _ _ => D a)
    (fun _ _ => stronglyMeasurable_const) (fun _ => Eventually.of_forall fun _ => continuous_const) T
  have hm : AEStronglyMeasurable (fun ω => driverMatrix D B T ω - driverMatrix D B 0 ω) P :=
    (((driverMatrix_adapted B ℱ hBa D T).mono (ℱ.le T)).sub
      ((driverMatrix_adapted B ℱ hBa D 0).mono (ℱ.le 0))).aestronglyMeasurable
  have hc : TendstoInMeasure P
      (fun (_ : ℕ) ω => driverMatrix D B T ω - driverMatrix D B 0 ω) atTop
      (fun ω => driverMatrix D B T ω - driverMatrix D B 0 ω) :=
    tendstoInMeasure_of_tendsto_ae (fun _ => hm) (Eventually.of_forall fun _ => tendsto_const_nhds)
  have he : (fun ω => driverMatrix D B T ω - driverMatrix D B 0 ω) =ᵐ[P]
      matrixItoSum hB ℱ hBa hind (fun a _ _ => D a)
        (fun _ _ => stronglyMeasurable_const) (fun _ => Eventually.of_forall fun _ => continuous_const) T := by
    have hs' := TendstoInMeasure.congr
      (fun n => Eventually.of_forall fun ω => constant_matrixItoLeftSum B D T n ω) ae_eq_rfl hs
    exact tendstoInMeasure_ae_unique hc hs'
  filter_upwards [he] with ω h
  have he' := congrArg (entry r i j) h
  rw [MatrixInitialCoefficientItoSum.entry_matrixItoSum hB ℱ hBa hind (fun a _ _ => D a)
    (fun _ _ => stronglyMeasurable_const) (fun _ => Eventually.of_forall fun _ => continuous_const) r i j T ω] at he'
  cases r <;> simpa [entry, matrixEntryCoordinate, ComplexItoProduct.complexCoordinate] using he'

/-- The actual source coefficient has zero nonsesquilinear contraction
with its own complex Brownian matrix directions. -/
lemma forward_driver_contraction (A : Matrix d d ℂ) :
    (∑ a : d × d × Bool, JointSourceMatrices.forwardDiffusion a A * NoiseAlgebra.direction a) = 0 := by
  have hz := NoiseAlgebra.sum_direction_mul_mul (1 : Matrix d d ℂ)
  simp only [Matrix.mul_one] at hz
  calc
    _ = InverseAlgebra.noiseScale • (A * ∑ a : d × d × Bool,
        NoiseAlgebra.direction a * NoiseAlgebra.direction a) := by
      simp only [JointSourceMatrices.forwardDiffusion, Matrix.smul_mul, Matrix.mul_assoc,
        Finset.smul_sum, Finset.mul_sum]
    _ = 0 := by rw [hz, Matrix.mul_zero, smul_zero]

/-- The source multiplicative process has actual zero mixed uniform mesh
against its own unscaled complex Brownian matrix, on every offset interval.
There is no state moment, bracket, inverse or reversal premise. -/
theorem multiplicative_mixedSum_tendstoInMeasure_zero
    (B : (d × d × Bool) → ℝ≥0 → Ω → ℝ) (hB : ∀ a, IsBrownianReal (B a) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ a, StronglyAdapted ℱ (B a))
    (hind : ∀ a s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B a t ω - B a s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ a b, a ≠ b → ∀ s t, s ≤ t →
      IndepFun (fun ω => B a t ω - B a s ω) (fun ω => B b t ω - B b s ω) P)
    (hjoint : ∀ a b, a ≠ b → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => (B a t ω - B a s ω, B b t ω - B b s ω)) inferInstance) (ℱ s) P)
    (ν : ℝ) (M : ℝ≥0 → Ω → Matrix d d ℂ) (hMa : StronglyAdapted ℱ M)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hMI : ∀ r i j T, (fun ω => matrixEntryCoordinate M r i j T ω - matrixEntryCoordinate M r i j 0 ω -
      ∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate (fun t ω => ν • M t ω) r i j u.toNNReal ω) =ᵐ[P]
      JointSourceMatrices.matrixIntegralValue B hB ℱ hBa hind JointSourceMatrices.forwardDiffusion
        JointSourceMatrices.continuous_forwardDiffusion M hMa hMc r i j T)
    (s u : ℝ≥0) :
    TendstoInMeasure P
      (fun n ω => MultiplicativeReversalMesh.mixedSum (fun t => M t ω)
        (fun t => driverMatrix NoiseAlgebra.direction B t ω) s u n) atTop
      (fun _ => (0 : Matrix d d ℂ)) := by
  let σ := fun (a : d × d × Bool) t ω => JointSourceMatrices.forwardDiffusion a (M t ω)
  let τ := fun (a : d × d × Bool) (_ : ℝ≥0) (_ : Ω) => NoiseAlgebra.direction a
  let a := fun t ω => ν • M t ω
  let W := driverMatrix NoiseAlgebra.direction B
  have hσa (j) : StronglyAdapted ℱ (σ j) := fun t =>
    (JointSourceMatrices.continuous_forwardDiffusion j).comp_stronglyMeasurable (hMa t)
  have hσc (j) : ∀ᵐ ω ∂P, Continuous (fun t => σ j t ω) :=
    hMc.mono fun _ h => (JointSourceMatrices.continuous_forwardDiffusion j).comp h
  have hτa (j) : StronglyAdapted ℱ (τ j) := fun _ => stronglyMeasurable_const
  have hτc (j) : ∀ᵐ ω ∂P, Continuous (fun t => τ j t ω) :=
    Eventually.of_forall fun _ => continuous_const
  have hac : ∀ᵐ ω ∂P, Continuous (fun t => a t ω) :=
    hMc.mono fun ω h => by
      change Continuous (fun t => ν • M t ω)
      exact (continuous_const : Continuous (fun _ : ℝ≥0 => ν)).smul h
  have hbc : ∀ᵐ ω ∂P, Continuous (fun _ : ℝ≥0 => (0 : Matrix d d ℂ)) :=
    Eventually.of_forall fun _ => continuous_const
  have hXI : ∀ r i j T, (fun ω => matrixEntryCoordinate M r i j T ω - matrixEntryCoordinate M r i j 0 ω -
      ∫ v in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate a r i j v.toNNReal ω) =ᵐ[P]
      coordinateItoSum hB ℱ hBa hind σ hσa hσc r i j T := by
    intro r i j T
    have heq : JointSourceMatrices.matrixIntegralValue B hB ℱ hBa hind JointSourceMatrices.forwardDiffusion
        JointSourceMatrices.continuous_forwardDiffusion M hMa hMc r i j T =
        coordinateItoSum hB ℱ hBa hind σ hσa hσc r i j T := by
      funext ω
      cases r <;> rfl
    rw [← heq]
    exact hMI r i j T
  have hYI := driverMatrix_canonical_residual B hB ℱ hBa hind NoiseAlgebra.direction
  have hXs := matrix_sde_timeShift hB ℱ hBa hind σ hσa hσc M a hac hXI s
  have hYs := matrix_sde_timeShift hB ℱ hBa hind τ hτa hτc W (fun _ _ => 0) hbc hYI s
  have has (r : Bool) (i j : d) : ∀ᵐ ω ∂P, ∀ v w, IntervalIntegrable
      (fun z : ℝ => matrixEntryCoordinate (shiftMatrix a s) r i j z.toNNReal ω) volume v w :=
    (matrixEntryCoordinate_continuous _ (shiftMatrix_continuous a hac s) r i j).mono
      fun _ h v w => (h.comp continuous_real_toNNReal).intervalIntegrable v w
  have hbs (r : Bool) (i j : d) : ∀ᵐ ω ∂P, ∀ v w, IntervalIntegrable
      (fun z : ℝ => matrixEntryCoordinate (shiftMatrix (fun _ _ => (0 : Matrix d d ℂ)) s) r i j z.toNNReal ω)
      volume v w :=
    (matrixEntryCoordinate_continuous _ (shiftMatrix_continuous _ hbc s) r i j).mono
      fun _ h v w => (h.comp continuous_real_toNNReal).intervalIntegrable v w
  have h := MatrixStateCovariationZero.matrix_state_mixedSum_tendstoInMeasure_zero
    (fun j => shiftedBrownian (B j) s) (fun j => shiftedBrownian_isBrownian (hB j) s)
    (shiftedFiltration ℱ s) (fun j => shiftedBrownian_adapted ℱ (B j) (hBa j) s)
    (fun j => shiftedBrownian_increment_indep ℱ (B j) (hind j) s)
    (MultiplicativeRestartVersion.shifted_cross B hcross s)
    (MultiplicativeRestartVersion.shifted_joint B ℱ hjoint s)
    (shiftMatrix M s) (shiftMatrix a s) (shiftMatrix W s) (shiftMatrix (fun _ _ => 0) s)
    (shiftMatrix_adapted ℱ M hMa s) (shiftMatrix_adapted ℱ W (driverMatrix_adapted B ℱ hBa _) s)
    has hbs (fun j => shiftMatrix (σ j) s) (fun j => shiftMatrix (τ j) s)
    (fun j => shiftMatrix_adapted ℱ (σ j) (hσa j) s)
    (fun j => shiftMatrix_adapted ℱ (τ j) (hτa j) s)
    (fun j => shiftMatrix_continuous (σ j) (hσc j) s)
    (fun j => shiftMatrix_continuous (τ j) (hτc j) s) hXs hYs
    (Eventually.of_forall fun ω t => forward_driver_contraction (M (s+t) ω)) u
  simpa only [MultiplicativeReversalMesh.mixedSum, shiftMatrix, zero_add] using h

end MatrixBougerol.MultiplicativeMeshCovariation
