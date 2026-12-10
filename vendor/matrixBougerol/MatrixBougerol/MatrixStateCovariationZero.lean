module

public import MatrixBougerol.ContinuousFiniteBilinearCovariation
public import MatrixBougerol.MultiplicativeReversalItoLimits
public import MatrixBougerol.ContinuousMatrixItoProduct

/-! Actual unconjugated matrix state mixed meshes vanish when the shared
driver coefficient contraction vanishes. No bracket, amplitude or moment
hypothesis is used. Matrix factor order is preserved. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory Matrix.Norms.L2Operator
open LaguerreGeneral.Internal
open MatrixBougerol.MatrixItoProduct MatrixBougerol.MatrixProcessItoProduct
open MatrixBougerol.VariationIto MatrixBougerol.MatrixInitialCoefficientIto
open MatrixBougerol.ContinuousMatrixItoProduct MatrixBougerol.FiniteBilinearIto
open MatrixBougerol.MultiplicativeReversalMesh MatrixBougerol.MultiplicativeReversalItoLimits

namespace MatrixBougerol.MatrixStateCovariationZero

/-- Actual canonical matrix SDEs have vanishing unconjugated mixed mesh
whenever the same-driver coefficient products sum to zero. The matrix
contraction is an algebraic input, not an assumed quadratic variation. -/
theorem matrix_state_mixedSum_tendstoInMeasure_zero
    {Ω d ι : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype d] [DecidableEq d] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : ι → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ j k, j ≠ k → ∀ s t, s ≤ t →
      IndepFun (fun ω => B j t ω - B j s ω) (fun ω => B k t ω - B k s ω) P)
    (hjoint : ∀ j k, j ≠ k → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => (B j t ω - B j s ω, B k t ω - B k s ω)) inferInstance) (ℱ s) P)
    (X a Y b : ℝ≥0 → Ω → Matrix d d ℂ)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (ha : ∀ r i j, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun u : ℝ => matrixEntryCoordinate a r i j u.toNNReal ω) volume s t)
    (hb : ∀ r i j, ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable
      (fun u : ℝ => matrixEntryCoordinate b r i j u.toNNReal ω) volume s t)
    (σ τ : ι → ℝ≥0 → Ω → Matrix d d ℂ)
    (hσa : ∀ j, StronglyAdapted ℱ (σ j)) (hτa : ∀ j, StronglyAdapted ℱ (τ j))
    (hσc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => σ j t ω))
    (hτc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => τ j t ω))
    (hXI : ∀ r i j S, (fun ω => matrixEntryCoordinate X r i j S ω -
      matrixEntryCoordinate X r i j 0 ω - ∫ u in Ioc (0 : ℝ) (S : ℝ),
        matrixEntryCoordinate a r i j u.toNNReal ω) =ᵐ[P]
      coordinateItoSum hB ℱ hBa hind σ hσa hσc r i j S)
    (hYI : ∀ r i j S, (fun ω => matrixEntryCoordinate Y r i j S ω -
      matrixEntryCoordinate Y r i j 0 ω - ∫ u in Ioc (0 : ℝ) (S : ℝ),
        matrixEntryCoordinate b r i j u.toNNReal ω) =ᵐ[P]
      coordinateItoSum hB ℱ hBa hind τ hτa hτc r i j S)
    (hcontract : ∀ᵐ ω ∂P, ∀ t, (∑ j, σ j t ω * τ j t ω) = 0)
    (T : ℝ≥0) :
    TendstoInMeasure P
      (fun n ω => mixedSum (fun t => X t ω) (fun t => Y t ω) 0 T n) atTop
      (fun _ => (0 : Matrix d d ℂ)) := by
  classical
  have hsum (r : Bool) (i j : d) (Z : ι → Matrix d d ℂ) :
      entry r i j (∑ k, Z k) = ∑ k, entry r i j (Z k) := by
    cases r <;> simp only [entry, Bool.false_eq_true, ↓reduceIte,
      Matrix.sum_apply, Complex.re_sum, Complex.im_sum]
  have hsub (r : Bool) (i j : d) (A C : Matrix d d ℂ) :
      entry r i j (A - C) = entry r i j A - entry r i j C := by cases r <;> rfl
  have hprod (r : Bool) (i j : d) (A C : Matrix d d ℂ) :
      (∑ p : (d × Bool) × (d × Bool), matrixMulCoeff r p.1 p.2 *
        (entry p.1.2 i p.1.1 A * entry p.2.2 p.2.1 j C)) = entry r i j (A * C) := by
    have h := bilinearProcess_matrix_coordinates
      (fun r i k => matrixEntryCoordinate (fun (_ : ℝ≥0) (_ : Unit) => A) r i k)
      (fun r k j => matrixEntryCoordinate (fun (_ : ℝ≥0) (_ : Unit) => C) r k j) r i j
    rw [asComplexMatrix_coordinates, asComplexMatrix_coordinates] at h
    simpa only [bilinearProcess, matrixEntryCoordinate, ComplexItoProduct.complexCoordinate, entry]
      using congrFun (congrFun h 0) ()
  have hcontraction (r : Bool) (i j : d) (A C : ι → Matrix d d ℂ) :
      (∑ p : (d × Bool) × (d × Bool), matrixMulCoeff r p.1 p.2 *
        ∑ k, entry p.1.2 i p.1.1 (A k) * entry p.2.2 p.2.1 j (C k)) =
        entry r i j (∑ k, A k * C k) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, hsum]
    exact Finset.sum_congr rfl fun k _ => hprod r i j (A k) (C k)
  have hm n : AEStronglyMeasurable
      (fun ω => mixedSum (fun t => X t ω) (fun t => Y t ω) 0 T n) P := by
    apply Finset.aestronglyMeasurable_fun_sum
    intro k hk
    exact (((hXa _).mono (ℱ.le _)).aestronglyMeasurable.sub
      ((hXa _).mono (ℱ.le _)).aestronglyMeasurable).mul
      (((hYa _).mono (ℱ.le _)).aestronglyMeasurable.sub
        ((hYa _).mono (ℱ.le _)).aestronglyMeasurable)
  apply matrix_tendstoInMeasure_of_entries
  · intro r i j n
    exact (continuous_entry r i j).comp_aestronglyMeasurable (hm n)
  · intro r i j
    have h := ContinuousFiniteBilinearCovariation.continuous_finite_bilinear_covariation_tendstoInMeasure
      B hB ℱ hBa hind hcross hjoint (matrixMulCoeff r)
      (fun u : d × Bool => matrixEntryCoordinate X u.2 i u.1)
      (fun u : d × Bool => matrixEntryCoordinate a u.2 i u.1)
      (fun v : d × Bool => matrixEntryCoordinate Y v.2 v.1 j)
      (fun v : d × Bool => matrixEntryCoordinate b v.2 v.1 j)
      (fun u => matrixEntryCoordinate_adapted ℱ X hXa u.2 i u.1)
      (fun v => matrixEntryCoordinate_adapted ℱ Y hYa v.2 v.1 j)
      (fun u => ha u.2 i u.1) (fun v => hb v.2 v.1 j)
      (fun u k => matrixEntryCoordinate (σ k) u.2 i u.1)
      (fun v k => matrixEntryCoordinate (τ k) v.2 v.1 j)
      (fun u k => matrixEntryCoordinate_adapted ℱ (σ k) (hσa k) u.2 i u.1)
      (fun v k => matrixEntryCoordinate_adapted ℱ (τ k) (hτa k) v.2 v.1 j)
      (fun u k => matrixEntryCoordinate_continuous (σ k) (hσc k) u.2 i u.1)
      (fun v k => matrixEntryCoordinate_continuous (τ k) (hτc k) v.2 v.1 j)
      (fun u S => hXI u.2 i u.1 S) (fun v S => hYI v.2 v.1 j S) T
    have hmesh n ω :
        (∑ k ∈ Finset.range (n + 1), ∑ p : (d × Bool) × (d × Bool), matrixMulCoeff r p.1 p.2 *
          ((matrixEntryCoordinate X p.1.2 i p.1.1 (uniformItoTime T n (k + 1)) ω -
              matrixEntryCoordinate X p.1.2 i p.1.1 (uniformItoTime T n k) ω) *
            (matrixEntryCoordinate Y p.2.2 p.2.1 j (uniformItoTime T n (k + 1)) ω -
              matrixEntryCoordinate Y p.2.2 p.2.1 j (uniformItoTime T n k) ω))) =
        entry r i j (mixedSum (fun t => X t ω) (fun t => Y t ω) 0 T n) := by
      have he : entry r i j (mixedSum (fun t => X t ω) (fun t => Y t ω) 0 T n) =
          ∑ k ∈ Finset.range (n + 1), entry r i j
            ((X (uniformItoTime T n (k + 1)) ω - X (uniformItoTime T n k) ω) *
              (Y (uniformItoTime T n (k + 1)) ω - Y (uniformItoTime T n k) ω)) := by
        cases r <;> simp only [entry, mixedSum, zero_add, Bool.false_eq_true, ↓reduceIte,
          Matrix.sum_apply, Complex.re_sum, Complex.im_sum]
      rw [he]
      apply Finset.sum_congr rfl
      intro k hk
      change (∑ p : (d × Bool) × (d × Bool), matrixMulCoeff r p.1 p.2 *
        ((entry p.1.2 i p.1.1 (X (uniformItoTime T n (k + 1)) ω) -
          entry p.1.2 i p.1.1 (X (uniformItoTime T n k) ω)) *
          (entry p.2.2 p.2.1 j (Y (uniformItoTime T n (k + 1)) ω) -
            entry p.2.2 p.2.1 j (Y (uniformItoTime T n k) ω)))) = _
      rw [← hprod r i j]
      simp_rw [hsub]
    have hzero : (fun ω => ∫ u in Ioc (0 : ℝ) (T : ℝ),
        ∑ p : (d × Bool) × (d × Bool), matrixMulCoeff r p.1 p.2 * ∑ k,
          matrixEntryCoordinate (σ k) p.1.2 i p.1.1 u.toNNReal ω *
            matrixEntryCoordinate (τ k) p.2.2 p.2.1 j u.toNNReal ω) =ᵐ[P]
        (fun ω => entry r i j (0 : Matrix d d ℂ)) := by
      filter_upwards [hcontract] with ω hc
      have he (u : ℝ) : (∑ p : (d × Bool) × (d × Bool), matrixMulCoeff r p.1 p.2 * ∑ k,
          matrixEntryCoordinate (σ k) p.1.2 i p.1.1 u.toNNReal ω *
            matrixEntryCoordinate (τ k) p.2.2 p.2.1 j u.toNNReal ω) = 0 := by
        change (∑ p : (d × Bool) × (d × Bool), matrixMulCoeff r p.1 p.2 * ∑ k,
          entry p.1.2 i p.1.1 (σ k u.toNNReal ω) * entry p.2.2 p.2.1 j (τ k u.toNNReal ω)) = 0
        rw [hcontraction, hc]
        cases r <;> rfl
      simp only [he, integral_zero]
      cases r <;> rfl
    exact TendstoInMeasure.congr (fun n => Eventually.of_forall fun ω => hmesh n ω) hzero h

end MatrixBougerol.MatrixStateCovariationZero
