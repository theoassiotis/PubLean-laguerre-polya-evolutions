module

public import MatrixBougerol.MatrixProcessItoProduct
public import MatrixBougerol.JointNoiseEmbedding

/-!
Zero extension of actual matrix-valued Itô coefficients from one tagged
Brownian subfamily to a common driver family, in the same filtration.
All displayed integrals are genuine canonical local Itô integrals.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal
open MatrixBougerol.MatrixItoProduct MatrixBougerol.ComplexItoProduct
open MatrixBougerol.MatrixProcessItoProduct MatrixBougerol.ContinuousMatrixItoProduct
open MatrixBougerol.JointNoiseEmbedding

namespace MatrixBougerol.MatrixNoiseEmbedding

/-- The literal matrix coefficient, extended by zero outside the selected block. -/
def taggedMatrixCoeff {Ω J n m : Type*} (tag : Bool)
    (σ : J → ℝ≥0 → Ω → Matrix n m ℂ) (p : Bool × J) : ℝ≥0 → Ω → Matrix n m ℂ :=
  if p.1 = tag then σ p.2 else fun _ _ => 0

lemma taggedMatrixCoeff_adapted {Ω J n m : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (tag : Bool) (σ : J → ℝ≥0 → Ω → Matrix n m ℂ)
    (hσa : ∀ j, StronglyAdapted ℱ (σ j)) (p : Bool × J) :
    StronglyAdapted ℱ (taggedMatrixCoeff tag σ p) := by
  by_cases hp : p.1 = tag
  · simpa only [taggedMatrixCoeff, hp, ite_true] using hσa p.2
  · simp only [taggedMatrixCoeff, hp, ite_false]
    exact fun _ => stronglyMeasurable_const

lemma taggedMatrixCoeff_continuous {Ω J n m : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (tag : Bool) (σ : J → ℝ≥0 → Ω → Matrix n m ℂ)
    (hσc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => σ j t ω)) (p : Bool × J) :
    ∀ᵐ ω ∂P, Continuous (fun t => taggedMatrixCoeff tag σ p t ω) := by
  by_cases hp : p.1 = tag
  · simpa only [taggedMatrixCoeff, hp, ite_true] using hσc p.2
  · simp only [taggedMatrixCoeff, hp, ite_false]
    exact Eventually.of_forall fun _ => continuous_const

lemma taggedMatrixCoeff_coordinate {Ω J n m : Type*} (tag : Bool)
    (σ : J → ℝ≥0 → Ω → Matrix n m ℂ) (p : Bool × J) (r : Bool) (i : n) (k : m) :
    matrixEntryCoordinate (taggedMatrixCoeff tag σ p) r i k =
      taggedCoeff tag (fun j => matrixEntryCoordinate (σ j) r i k) p := by
  by_cases hp : p.1 = tag
  · simp only [taggedMatrixCoeff, taggedCoeff, hp, ite_true]
  · funext t ω
    cases r <;> simp [taggedMatrixCoeff, taggedCoeff, hp, matrixEntryCoordinate, complexCoordinate]

variable {Ω J n m : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  (B : (Bool × J) → ℝ≥0 → Ω → ℝ) (hB : ∀ p, IsBrownianReal (B p) P)
  (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ p, StronglyAdapted ℱ (B p))
  (hind : ∀ p s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B p t ω - B p s ω) inferInstance) (ℱ s) P)
  (tag : Bool) (σ : J → ℝ≥0 → Ω → Matrix n m ℂ)
  (hσa : ∀ j, StronglyAdapted ℱ (σ j))
  (hσc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => σ j t ω))

/-- Literal matrix and scalar zero extensions give the same canonical integral. -/
lemma tagged_matrix_integral_eq (p : Bool × J) (r : Bool) (i : n) (k : m) :
    continuousLocalIto (hB p) ℱ (hBa p) (hind p)
      (matrixEntryCoordinate (taggedMatrixCoeff tag σ p) r i k)
      (matrixEntryCoordinate_adapted ℱ _ (taggedMatrixCoeff_adapted ℱ tag σ hσa p) r i k)
      (matrixEntryCoordinate_continuous _ (taggedMatrixCoeff_continuous tag σ hσc p) r i k) =
    continuousLocalIto (hB p) ℱ (hBa p) (hind p)
      (taggedCoeff tag (fun j => matrixEntryCoordinate (σ j) r i k) p)
      (taggedCoeff_adapted ℱ tag _ (fun j => matrixEntryCoordinate_adapted ℱ _ (hσa j) r i k) p)
      (taggedCoeff_continuous tag _ (fun j => matrixEntryCoordinate_continuous _ (hσc j) r i k) p) :=
  continuousLocalIto_eq_of_integrand_eq (hB p) ℱ (hBa p) (hind p) _ _ _ _ _ _
    (taggedMatrixCoeff_coordinate tag σ p r i k)

/-- Actual canonical sums agree with the selected driver block, for all times
on one event. This operation uses no distinct-driver independence premise. -/
theorem tagged_matrix_sum_ito [Fintype J] (r : Bool) (i : n) (k : m) :
    ∀ᵐ ω ∂P, ∀ T,
      (∑ p, continuousLocalIto (hB p) ℱ (hBa p) (hind p)
        (matrixEntryCoordinate (taggedMatrixCoeff tag σ p) r i k)
        (matrixEntryCoordinate_adapted ℱ _ (taggedMatrixCoeff_adapted ℱ tag σ hσa p) r i k)
        (matrixEntryCoordinate_continuous _ (taggedMatrixCoeff_continuous tag σ hσc p) r i k) T ω) =
      ∑ j, continuousLocalIto (hB (tag, j)) ℱ (hBa (tag, j)) (hind (tag, j))
        (matrixEntryCoordinate (σ j) r i k)
        (matrixEntryCoordinate_adapted ℱ _ (hσa j) r i k)
        (matrixEntryCoordinate_continuous _ (hσc j) r i k) T ω := by
  simp_rw [tagged_matrix_integral_eq B hB ℱ hBa hind tag σ hσa hσc]
  exact tagged_sum_ito B hB ℱ hBa hind tag (fun j => matrixEntryCoordinate (σ j) r i k)
    (fun j => matrixEntryCoordinate_adapted ℱ _ (hσa j) r i k)
    (fun j => matrixEntryCoordinate_continuous _ (hσc j) r i k)

/-- An actual restricted-family matrix-coordinate SDE is the actual common-
family SDE for the literal zero-extended matrix coefficients. -/
theorem tagged_matrix_sde [Fintype J] (X a : ℝ≥0 → Ω → Matrix n m ℂ)
    (hXI : ∀ r i k T, (fun ω => matrixEntryCoordinate X r i k T ω -
      matrixEntryCoordinate X r i k 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate a r i k u.toNNReal ω) =ᵐ[P] fun ω =>
      ∑ j, continuousLocalIto (hB (tag, j)) ℱ (hBa (tag, j)) (hind (tag, j))
        (matrixEntryCoordinate (σ j) r i k)
        (matrixEntryCoordinate_adapted ℱ _ (hσa j) r i k)
        (matrixEntryCoordinate_continuous _ (hσc j) r i k) T ω) :
    ∀ r i k T, (fun ω => matrixEntryCoordinate X r i k T ω -
      matrixEntryCoordinate X r i k 0 ω - ∫ u in Ioc (0 : ℝ) (T : ℝ),
        matrixEntryCoordinate a r i k u.toNNReal ω) =ᵐ[P] fun ω =>
      ∑ p, continuousLocalIto (hB p) ℱ (hBa p) (hind p)
        (matrixEntryCoordinate (taggedMatrixCoeff tag σ p) r i k)
        (matrixEntryCoordinate_adapted ℱ _ (taggedMatrixCoeff_adapted ℱ tag σ hσa p) r i k)
        (matrixEntryCoordinate_continuous _ (taggedMatrixCoeff_continuous tag σ hσc p) r i k) T ω := by
  intro r i k T
  simp_rw [tagged_matrix_integral_eq B hB ℱ hBa hind tag σ hσa hσc]
  exact tagged_sde B hB ℱ hBa hind tag (fun j => matrixEntryCoordinate (σ j) r i k)
    (fun j => matrixEntryCoordinate_adapted ℱ _ (hσa j) r i k)
    (fun j => matrixEntryCoordinate_continuous _ (hσc j) r i k)
    (matrixEntryCoordinate X r i k) (matrixEntryCoordinate a r i k) (hXI r i k) T

end MatrixBougerol.MatrixNoiseEmbedding
