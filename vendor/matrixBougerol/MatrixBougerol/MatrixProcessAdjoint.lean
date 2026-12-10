module

public import MatrixBougerol.VariationIto
public import MatrixBougerol.MultiplicativeAdjointDynamics

/-!
Adjoint transfer of genuine matrix-valued canonical SDE representations.
Conjugation swaps the matrix indices and negates the imaginary coordinate;
actual scalar integral linearity transfers that operation through the noise.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal
open MatrixBougerol.MatrixItoProduct MatrixBougerol.ComplexItoProduct
open MatrixBougerol.MatrixProcessItoProduct MatrixBougerol.ContinuousMatrixItoProduct
open MatrixBougerol.VariationIto MatrixBougerol.MultiplicativeAdjointDynamics

namespace MatrixBougerol.MatrixProcessAdjoint

lemma adjoint_adapted {Ω n : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → Matrix n n ℂ) (hXa : StronglyAdapted ℱ X) :
    StronglyAdapted ℱ (fun t ω => (X t ω)ᴴ) :=
  fun t => (continuous_id.matrix_conjTranspose : Continuous (fun A : Matrix n n ℂ => Aᴴ))
    |>.comp_stronglyMeasurable (hXa t)

lemma adjoint_continuous {Ω n : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (X : ℝ≥0 → Ω → Matrix n n ℂ) (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) :
    ∀ᵐ ω ∂P, Continuous (fun t => (X t ω)ᴴ) :=
  hXc.mono fun _ hc => hc.matrix_conjTranspose

lemma coordinate_adjoint {Ω n : Type*} (X : ℝ≥0 → Ω → Matrix n n ℂ)
    (r : Bool) (i k : n) :
    matrixEntryCoordinate (fun t ω => (X t ω)ᴴ) r i k =
      fun t ω => (if r then (-1 : ℝ) else 1) * matrixEntryCoordinate X r k i t ω := by
  funext t ω
  cases r <;> simp [matrixEntryCoordinate, complexCoordinate, Matrix.conjTranspose_apply]

section Integral

variable {Ω n ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype n] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ι → ℝ≥0 → Ω → ℝ} (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (σ : ι → ℝ≥0 → Ω → Matrix n n ℂ)
    (hσa : ∀ j, StronglyAdapted ℱ (σ j))
    (hσc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => σ j t ω))

/-- Literal adjoint coefficients produce the adjoint coordinate noise sum,
with one probability-one event for every time and matrix coordinate. -/
theorem coordinateItoSum_adjoint :
    ∀ᵐ ω ∂P, ∀ T r i k,
      coordinateItoSum hB ℱ hBa hind (fun j t ω => (σ j t ω)ᴴ)
        (fun j => adjoint_adapted ℱ (σ j) (hσa j))
        (fun j => adjoint_continuous (σ j) (hσc j)) r i k T ω =
      (if r then (-1 : ℝ) else 1) * coordinateItoSum hB ℱ hBa hind σ hσa hσc r k i T ω := by
  have hlin j r i k := continuousLocalIto_const_mul (hB j) ℱ (hBa j) (hind j)
    (if r then (-1 : ℝ) else 1) (matrixEntryCoordinate (σ j) r k i)
    (matrixEntryCoordinate_adapted ℱ _ (hσa j) r k i)
    (matrixEntryCoordinate_continuous _ (hσc j) r k i)
  have heq j r i k := continuousLocalIto_eq_of_integrand_eq (hB j) ℱ (hBa j) (hind j)
    (matrixEntryCoordinate (fun t ω => (σ j t ω)ᴴ) r i k)
    (fun t ω => (if r then (-1 : ℝ) else 1) * matrixEntryCoordinate (σ j) r k i t ω)
    (matrixEntryCoordinate_adapted ℱ _ (adjoint_adapted ℱ (σ j) (hσa j)) r i k)
    (fun t => (matrixEntryCoordinate_adapted ℱ _ (hσa j) r k i t).const_mul _)
    (matrixEntryCoordinate_continuous _ (adjoint_continuous (σ j) (hσc j)) r i k)
    ((matrixEntryCoordinate_continuous _ (hσc j) r k i).mono fun _ hc => continuous_const.mul hc)
    (coordinate_adjoint (σ j) r i k)
  filter_upwards [ae_all_iff.mpr (fun j => ae_all_iff.mpr (fun r =>
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (hlin j r i))))] with ω hl
  intro T r i k
  unfold coordinateItoSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact (congrFun (congrFun (heq j r i k) T) ω).trans (hl j r i k T)



theorem matrix_adjoint_sde (X a : ℝ≥0 → Ω → Matrix n n ℂ)
    (hXI : ∀ r i k T, (fun ω => matrixEntryCoordinate X r i k T ω -
      matrixEntryCoordinate X r i k 0 ω -
      ∫ u in Ioc (0 : ℝ) (T : ℝ), matrixEntryCoordinate a r i k u.toNNReal ω) =ᵐ[P]
      coordinateItoSum hB ℱ hBa hind σ hσa hσc r i k T) :
    ∀ r i k T, (fun ω => matrixEntryCoordinate (fun t ω => (X t ω)ᴴ) r i k T ω -
      matrixEntryCoordinate (fun t ω => (X t ω)ᴴ) r i k 0 ω -
      ∫ u in Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate (fun t ω => (a t ω)ᴴ) r i k u.toNNReal ω) =ᵐ[P]
      coordinateItoSum hB ℱ hBa hind (fun j t ω => (σ j t ω)ᴴ)
        (fun j => adjoint_adapted ℱ (σ j) (hσa j))
        (fun j => adjoint_continuous (σ j) (hσc j)) r i k T := by
  intro r i k T
  filter_upwards [hXI r k i T, coordinateItoSum_adjoint hB ℱ hBa hind σ hσa hσc] with ω hx hs
  rw [hs T r i k]
  simp only [coordinate_adjoint, integral_const_mul]
  rw [← hx]
  ring

end Integral

end MatrixBougerol.MatrixProcessAdjoint
