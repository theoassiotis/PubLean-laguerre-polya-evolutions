module

public import MatrixBougerol.MatrixInitialCoefficientIto

/-! Finite-driver matrix initial-coefficient pullout. The matrix-valued sum
is literal reconstruction of the existing canonical coordinateItoSum. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal
open MatrixBougerol.MatrixItoProduct MatrixBougerol.ComplexItoProduct
open MatrixBougerol.VariationIto MatrixBougerol.MatrixInitialCoefficientIto

namespace MatrixBougerol.MatrixInitialCoefficientItoSum

variable {Ω n ι : Type*} [Fintype n] [Fintype ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ι → ℝ≥0 → Ω → ℝ} (hB : ∀ j, IsBrownianReal (B j) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
  (hind : ∀ j s t, s ≤ t → Indep
    (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)

/-- A genuine finite matrix-valued canonical local integral, reconstructed
from its existing real coordinate integrals. -/
noncomputable def matrixItoSum (σ : ι → ℝ≥0 → Ω → Matrix n n ℂ)
    (hσa : ∀ j, StronglyAdapted ℱ (σ j))
    (hσc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => σ j t ω)) :
    ℝ≥0 → Ω → Matrix n n ℂ :=
  asComplexMatrix (coordinateItoSum hB ℱ hBa hind σ hσa hσc)

omit [Fintype n] in
theorem entry_matrixItoSum (σ : ι → ℝ≥0 → Ω → Matrix n n ℂ)
    (hσa : ∀ j, StronglyAdapted ℱ (σ j))
    (hσc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => σ j t ω))
    (r : Bool) (i k : n) (T : ℝ≥0) (ω : Ω) :
    entry r i k (matrixItoSum hB ℱ hBa hind σ hσa hσc T ω) =
      coordinateItoSum hB ℱ hBa hind σ hσa hσc r i k T ω := by
  cases r <;> rfl

omit [Fintype n] in
theorem matrixItoSum_eq_sum (σ : ι → ℝ≥0 → Ω → Matrix n n ℂ)
    (hσa : ∀ j, StronglyAdapted ℱ (σ j))
    (hσc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => σ j t ω))
    (T : ℝ≥0) (ω : Ω) :
    matrixItoSum hB ℱ hBa hind σ hσa hσc T ω =
      ∑ j, matrixLocalIto (hB j) ℱ (hBa j) (hind j) (σ j) (hσa j) (hσc j) T ω := by
  apply Matrix.ext
  intro i k
  apply Complex.ext <;>
    simp [matrixItoSum, matrixLocalIto, asComplexMatrix, coordinateItoSum, Matrix.sum_apply,
      Complex.re_sum, Complex.im_sum]

/-- Left pullout for the actual finite-driver matrix integral. Independence
between different Brownian coordinates is unnecessary for this linear result. -/
theorem matrixItoSum_initial_left (C : Ω → Matrix n n ℂ)
    (hC : StronglyMeasurable[ℱ 0] C) (σ : ι → ℝ≥0 → Ω → Matrix n n ℂ)
    (hσa : ∀ j, StronglyAdapted ℱ (σ j))
    (hσc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => σ j t ω)) :
    ∀ᵐ ω ∂P, ∀ T,
      matrixItoSum hB ℱ hBa hind (fun j t ω => C ω * σ j t ω)
        (fun j => left_adapted ℱ C hC (σ j) (hσa j))
        (fun j => left_continuous C (σ j) (hσc j)) T ω =
      C ω * matrixItoSum hB ℱ hBa hind σ hσa hσc T ω := by
  have he j := matrixLocalIto_initial_left (hB j) ℱ (hBa j) (hind j)
    C hC (σ j) (hσa j) (hσc j)
  filter_upwards [ae_all_iff.mpr he] with ω he
  intro T
  rw [matrixItoSum_eq_sum, matrixItoSum_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => he j T

/-- Right pullout for the actual finite-driver matrix integral. -/
theorem matrixItoSum_initial_right (C : Ω → Matrix n n ℂ)
    (hC : StronglyMeasurable[ℱ 0] C) (σ : ι → ℝ≥0 → Ω → Matrix n n ℂ)
    (hσa : ∀ j, StronglyAdapted ℱ (σ j))
    (hσc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => σ j t ω)) :
    ∀ᵐ ω ∂P, ∀ T,
      matrixItoSum hB ℱ hBa hind (fun j t ω => σ j t ω * C ω)
        (fun j => right_adapted ℱ C hC (σ j) (hσa j))
        (fun j => right_continuous C (σ j) (hσc j)) T ω =
      matrixItoSum hB ℱ hBa hind σ hσa hσc T ω * C ω := by
  have he j := matrixLocalIto_initial_right (hB j) ℱ (hBa j) (hind j)
    C hC (σ j) (hσa j) (hσc j)
  filter_upwards [ae_all_iff.mpr he] with ω he
  intro T
  rw [matrixItoSum_eq_sum, matrixItoSum_eq_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => he j T

/-- Arbitrary initial matrices pull out on their original sides, on one
event for all times. This applies to inverse conjugations once their initial
measurability in the chosen enlargement has been established. -/
theorem matrixItoSum_initial_two_sided (C D : Ω → Matrix n n ℂ)
    (hC : StronglyMeasurable[ℱ 0] C) (hD : StronglyMeasurable[ℱ 0] D)
    (σ : ι → ℝ≥0 → Ω → Matrix n n ℂ)
    (hσa : ∀ j, StronglyAdapted ℱ (σ j))
    (hσc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => σ j t ω)) :
    ∀ᵐ ω ∂P, ∀ T,
      matrixItoSum hB ℱ hBa hind (fun j t ω => C ω * σ j t ω * D ω)
        (fun j => right_adapted ℱ D hD _ (left_adapted ℱ C hC (σ j) (hσa j)))
        (fun j => right_continuous D _ (left_continuous C (σ j) (hσc j))) T ω =
      C ω * matrixItoSum hB ℱ hBa hind σ hσa hσc T ω * D ω := by
  have hl := matrixItoSum_initial_left hB ℱ hBa hind C hC σ hσa hσc
  have hr := matrixItoSum_initial_right hB ℱ hBa hind D hD
    (fun j t ω => C ω * σ j t ω)
    (fun j => left_adapted ℱ C hC (σ j) (hσa j))
    (fun j => left_continuous C (σ j) (hσc j))
  filter_upwards [hl, hr] with ω hl hr
  intro T
  exact (hr T).trans (congrArg (fun A : Matrix n n ℂ => A * D ω) (hl T))

end MatrixBougerol.MatrixInitialCoefficientItoSum
