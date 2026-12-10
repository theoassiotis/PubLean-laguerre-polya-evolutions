module

public import MatrixBougerol.MatrixInitialCoefficientItoSum

/-! Matrix ordinary-integral pullout and the induced actual canonical SDE
transformation by an arbitrary initial measurable left matrix coefficient. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal
open MatrixBougerol.MatrixItoProduct MatrixBougerol.ComplexItoProduct
open MatrixBougerol.VariationIto MatrixBougerol.MatrixInitialCoefficientIto
open MatrixBougerol.MatrixInitialCoefficientItoSum

namespace MatrixBougerol.MatrixInitialCoefficientItoSDE

variable {Ω n : Type*} [Fintype n] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- Literal coordinatewise matrix Lebesgue-time integral. -/
noncomputable def matrixTimeIntegral (a : ℝ≥0 → Ω → Matrix n n ℂ) :
    ℝ≥0 → Ω → Matrix n n ℂ :=
  asComplexMatrix fun r i j T ω =>
    ∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate a r i j u.toNNReal ω

omit [Fintype n] [IsProbabilityMeasure P] in
theorem entry_matrixTimeIntegral (a : ℝ≥0 → Ω → Matrix n n ℂ)
    (r : Bool) (i j : n) (T : ℝ≥0) (ω : Ω) :
    entry r i j (matrixTimeIntegral a T ω) =
      ∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate a r i j u.toNNReal ω := by
  cases r <;> rfl

omit [IsProbabilityMeasure P] in
theorem matrixTimeIntegral_initial_left (C : Ω → Matrix n n ℂ)
    (a : ℝ≥0 → Ω → Matrix n n ℂ)
    (hac : ∀ᵐ ω ∂P, Continuous (fun t => a t ω)) :
    ∀ᵐ ω ∂P, ∀ T,
      matrixTimeIntegral (fun t ω => C ω*a t ω) T ω = C ω*matrixTimeIntegral a T ω := by
  filter_upwards [hac] with ω hc
  intro T
  have he (r : Bool) (i j : n) :
      entry r i j (matrixTimeIntegral (fun t ω => C ω*a t ω) T ω) =
        entry r i j (C ω*matrixTimeIntegral a T ω) := by
    have hi (p : n × Bool × Bool) : IntegrableOn
        (fun u : ℝ => complexMulCoeff r p.2.1 p.2.2 *
          (entry p.2.1 i p.1 (C ω)*entry p.2.2 p.1 j (a u.toNNReal ω)))
        (Ioc (0 : ℝ) (T : ℝ)) := by
      apply Integrable.const_mul
      apply Integrable.const_mul
      apply (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      exact (((continuous_entry p.2.2 p.1 j).comp hc).comp continuous_real_toNNReal).intervalIntegrable 0 T
    rw [entry_matrixTimeIntegral]
    calc
      _ = ∫ u in Ioc (0 : ℝ) (T : ℝ), ∑ p : n × Bool × Bool,
          complexMulCoeff r p.2.1 p.2.2 *
            (entry p.2.1 i p.1 (C ω)*entry p.2.2 p.1 j (a u.toNNReal ω)) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun u => entry_product_expansion (C ω) (a u.toNNReal ω) r i j
      _ = ∑ p : n × Bool × Bool, ∫ u in Ioc (0 : ℝ) (T : ℝ),
          complexMulCoeff r p.2.1 p.2.2 *
            (entry p.2.1 i p.1 (C ω)*entry p.2.2 p.1 j (a u.toNNReal ω)) :=
        integral_finsetSum _ fun p _ => hi p
      _ = _ := by
        rw [entry_product_expansion]
        simp only [integral_const_mul, entry_matrixTimeIntegral]
        rfl
  apply Matrix.ext
  intro i j
  exact Complex.ext (he false i j) (he true i j)

omit [IsProbabilityMeasure P] in
theorem matrixTimeIntegral_initial_right (C : Ω → Matrix n n ℂ)
    (a : ℝ≥0 → Ω → Matrix n n ℂ)
    (hac : ∀ᵐ ω ∂P, Continuous (fun t => a t ω)) :
    ∀ᵐ ω ∂P, ∀ T,
      matrixTimeIntegral (fun t ω => a t ω*C ω) T ω = matrixTimeIntegral a T ω*C ω := by
  filter_upwards [hac] with ω hc
  intro T
  have he (r : Bool) (i j : n) :
      entry r i j (matrixTimeIntegral (fun t ω => a t ω*C ω) T ω) =
        entry r i j (matrixTimeIntegral a T ω*C ω) := by
    have hi (p : n × Bool × Bool) : IntegrableOn
        (fun u : ℝ => complexMulCoeff r p.2.1 p.2.2 *
          (entry p.2.2 p.1 j (C ω)*entry p.2.1 i p.1 (a u.toNNReal ω)))
        (Ioc (0 : ℝ) (T : ℝ)) := by
      apply Integrable.const_mul
      apply Integrable.const_mul
      apply (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      exact (((continuous_entry p.2.1 i p.1).comp hc).comp continuous_real_toNNReal).intervalIntegrable 0 T
    rw [entry_matrixTimeIntegral]
    calc
      _ = ∫ u in Ioc (0 : ℝ) (T : ℝ), ∑ p : n × Bool × Bool,
          complexMulCoeff r p.2.1 p.2.2 *
            (entry p.2.2 p.1 j (C ω)*entry p.2.1 i p.1 (a u.toNNReal ω)) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun u => entry_right_product_expansion (C ω) (a u.toNNReal ω) r i j
      _ = ∑ p : n × Bool × Bool, ∫ u in Ioc (0 : ℝ) (T : ℝ),
          complexMulCoeff r p.2.1 p.2.2 *
            (entry p.2.2 p.1 j (C ω)*entry p.2.1 i p.1 (a u.toNNReal ω)) :=
        integral_finsetSum _ fun p _ => hi p
      _ = _ := by
        rw [entry_right_product_expansion]
        simp only [integral_const_mul, entry_matrixTimeIntegral]
        rfl
  apply Matrix.ext
  intro i j
  exact Complex.ext (he false i j) (he true i j)

omit [IsProbabilityMeasure P] in
theorem matrixTimeIntegral_initial_two_sided (C D : Ω → Matrix n n ℂ)
    (a : ℝ≥0 → Ω → Matrix n n ℂ)
    (hac : ∀ᵐ ω ∂P, Continuous (fun t => a t ω)) :
    ∀ᵐ ω ∂P, ∀ T,
      matrixTimeIntegral (fun t ω => C ω*a t ω*D ω) T ω =
        C ω*matrixTimeIntegral a T ω*D ω := by
  filter_upwards [matrixTimeIntegral_initial_left C a hac,
    matrixTimeIntegral_initial_right D (fun t ω => C ω*a t ω) (left_continuous C a hac)]
    with ω hl hr
  intro T
  exact (hr T).trans (congrArg (fun A : Matrix n n ℂ => A*D ω) (hl T))

section Canonical

variable {ι : Type*} [Fintype ι] {B : ι → ℝ≥0 → Ω → ℝ}
  (hB : ∀ j, IsBrownianReal (B j) P) (ℱ : Filtration ℝ≥0 mΩ)
  (hBa : ∀ j, StronglyAdapted ℱ (B j))
  (hind : ∀ j s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
  (σ : ι → ℝ≥0 → Ω → Matrix n n ℂ)
  (hσa : ∀ j, StronglyAdapted ℱ (σ j))
  (hσc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => σ j t ω))

/-- The supplied genuine canonical coordinate equations give a whole-matrix
equation at each deterministic time. No new solution predicate is introduced. -/
theorem matrix_residual_of_coordinates (X a : ℝ≥0 → Ω → Matrix n n ℂ)
    (hXI : ∀ r i j T, (fun ω => matrixEntryCoordinate X r i j T ω -
      matrixEntryCoordinate X r i j 0 ω -
      ∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate a r i j u.toNNReal ω) =ᵐ[P]
      coordinateItoSum hB ℱ hBa hind σ hσa hσc r i j T) (T : ℝ≥0) :
    (fun ω => X T ω-X 0 ω-matrixTimeIntegral a T ω) =ᵐ[P]
      matrixItoSum hB ℱ hBa hind σ hσa hσc T := by
  filter_upwards [ae_all_iff.mpr fun r => ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hXI r i j T]
    with ω hω
  apply Matrix.ext
  intro i j
  apply Complex.ext
  · have h := hω false i j
    change (X T ω i j).re - (X 0 ω i j).re - _ = _ at h
    simpa only [Matrix.sub_apply, Complex.sub_re,
      show (matrixTimeIntegral a T ω i j).re = _ from entry_matrixTimeIntegral a false i j T ω,
      show (matrixItoSum hB ℱ hBa hind σ hσa hσc T ω i j).re = _ from
        entry_matrixItoSum hB ℱ hBa hind σ hσa hσc false i j T ω] using h
  · have h := hω true i j
    change (X T ω i j).im - (X 0 ω i j).im - _ = _ at h
    simpa only [Matrix.sub_apply, Complex.sub_im,
      show (matrixTimeIntegral a T ω i j).im = _ from entry_matrixTimeIntegral a true i j T ω,
      show (matrixItoSum hB ℱ hBa hind σ hσa hσc T ω i j).im = _ from
        entry_matrixItoSum hB ℱ hBa hind σ hσa hσc true i j T ω] using h

/-- Initial left multiplication transforms an actual matrix SDE, with no
state or coefficient amplitude/moment restrictions and no cross-driver input. -/
theorem matrix_initial_left_sde (C : Ω → Matrix n n ℂ)
    (hC : StronglyMeasurable[ℱ 0] C) (X a : ℝ≥0 → Ω → Matrix n n ℂ)
    (hac : ∀ᵐ ω ∂P, Continuous (fun t => a t ω))
    (hXI : ∀ r i j T, (fun ω => matrixEntryCoordinate X r i j T ω -
      matrixEntryCoordinate X r i j 0 ω -
      ∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate a r i j u.toNNReal ω) =ᵐ[P]
      coordinateItoSum hB ℱ hBa hind σ hσa hσc r i j T) :
    ∀ r i j T, (fun ω => matrixEntryCoordinate (fun t ω => C ω*X t ω) r i j T ω -
      matrixEntryCoordinate (fun t ω => C ω*X t ω) r i j 0 ω -
      ∫ u in Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate (fun t ω => C ω*a t ω) r i j u.toNNReal ω) =ᵐ[P]
      coordinateItoSum hB ℱ hBa hind (fun j t ω => C ω*σ j t ω)
        (fun j => left_adapted ℱ C hC (σ j) (hσa j))
        (fun j => left_continuous C (σ j) (hσc j)) r i j T := by
  intro r i j T
  filter_upwards [matrix_residual_of_coordinates hB ℱ hBa hind σ hσa hσc X a hXI T,
    matrixTimeIntegral_initial_left C a hac,
    matrixItoSum_initial_left hB ℱ hBa hind C hC σ hσa hσc] with ω hx hd hi
  have he : C ω*X T ω-C ω*X 0 ω-matrixTimeIntegral (fun t ω => C ω*a t ω) T ω =
      matrixItoSum hB ℱ hBa hind (fun j t ω => C ω*σ j t ω)
        (fun j => left_adapted ℱ C hC (σ j) (hσa j))
        (fun j => left_continuous C (σ j) (hσc j)) T ω := by
    rw [hd T, hi T, ← Matrix.mul_sub, ← Matrix.mul_sub, hx]
  have h := congrArg (entry r i j) he
  have hs (A D : Matrix n n ℂ) : entry r i j (A-D) = entry r i j A-entry r i j D := by
    cases r <;> rfl
  rw [hs, hs, entry_matrixTimeIntegral, entry_matrixItoSum] at h
  exact h

end Canonical

end MatrixBougerol.MatrixInitialCoefficientItoSDE
