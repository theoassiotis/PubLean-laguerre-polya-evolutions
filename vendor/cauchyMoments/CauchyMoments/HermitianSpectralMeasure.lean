/- Normalized spectral transport for actual Hermitian Cauchy class statistics. -/
module
public import CauchyMoments.HermitianClassObservables
public import CauchyMoments.HermitianCauchyMeasure
public import CauchyMoments.WeylIntegration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# The normalized actual Hermitian Cauchy spectral bridge

The proved entry-coordinate Weyl formula is applied to the literal determinant
density times a nonnegative measurable class test. The exact printed matrix
normalizer cancels the proved angular constant and the actual labeled
normalizer. This identifies class-test integrals with those of the existing
normalized labeled eigenvalue law, and proves the actual matrix law is a
probability measure for every `s>0` and every size.

Every measurable class statistic has the same pushforward under these two
actual measures. Applying this measure identity to the identity test proves
Bochner integrability equivalence and integral transport, including complex
statistics, without an integrability premise in the transport identity.
No Weyl formula, density law, convergence statement, or probability property
is assumed as a source input: the corresponding proved producers are used.
-/

public section
noncomputable section
open Matrix MeasureTheory Set
open scoped ENNReal
namespace CauchyMoments

/-- The pointwise cancellation of the actual printed matrix normalizer and
angular factor against the actual labeled eigenvalue density. -/
theorem cauchyWeylAngular_mul_diagonal_density (s : ℝ) (N : ℕ) (hs : 0<s) (x : Fin N → ℝ) :
    cauchyWeylAngularConstant N*(eigenvalueVandermonde x)^2*
      hermitianCauchyDensity s N hs (hermitianDiagonal x) = cauchyEigenvalueDensity s N hs x := by
  rw [hermitianCauchyDensity_diagonal s N hs,
    printedCauchyMatrixNormalizer_eq_angular_mul_actual s N hs,cauchyEigenvalueDensity]
  have hc : cauchyWeylAngularConstant N≠0 := (cauchyWeylAngularConstant_pos N).ne'
  have hZ : cauchyEigenvalueNormalizer s N hs≠0 := (cauchyEigenvalueNormalizer_pos s N hs).ne'
  field_simp [hc,hZ]

/-- Nonnegative class-test transport from the literal matrix density to the
actual normalized labeled eigenvalue law. -/
theorem lintegral_hermitianCauchyMeasure_eq_eigenvalue
    (s : ℝ) (N : ℕ) (hs : 0<s) (F : HermitianMatrix N → ℝ≥0∞)
    (hF : Measurable F) (hclass : HermitianClassFunction F) :
    (∫⁻ H,F H ∂hermitianCauchyMeasure s N hs) =
      ∫⁻ x : Fin N → ℝ,F (hermitianDiagonal x) ∂cauchyEigenvalueMeasure s N hs := by
  have hd := (continuous_hermitianCauchyDensity s N hs).measurable.ennreal_ofReal
  let G : HermitianMatrix N → ℝ≥0∞ := fun H => ENNReal.ofReal (hermitianCauchyDensity s N hs H)*F H
  have hG : Measurable G := hd.mul hF
  have hcG : HermitianClassFunction G := by
    intro U H
    dsimp only [G]
    rw [hermitianCauchyDensity_conjugate,hclass U H]
  rw [hermitianCauchyMeasure,lintegral_withDensity_eq_lintegral_mul _ hd hF]
  change (∫⁻ H,G H ∂hermitianEntryMeasure N)=_
  rw [lintegral_hermitianEntryMeasure_eq_spectral N G hG hcG]
  have hFD : Measurable (fun x : Fin N → ℝ => F (hermitianDiagonal x)) :=
    hF.comp (measurable_hermitianDiagonal N)
  rw [cauchyEigenvalueMeasure,lintegral_withDensity_eq_lintegral_mul _
    (continuous_cauchyEigenvalueDensity s N hs).measurable.ennreal_ofReal hFD]
  rw [←lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_congr
  intro x
  dsimp only [G,Pi.mul_apply]
  have he := congrArg ENNReal.ofReal (cauchyWeylAngular_mul_diagonal_density s N hs x)
  rw [ENNReal.ofReal_mul (mul_nonneg (cauchyWeylAngularConstant_pos N).le (sq_nonneg _)),
    ENNReal.ofReal_mul (cauchyWeylAngularConstant_pos N).le] at he
  rw [←mul_assoc,←mul_assoc,he]

/-- Equality of actual pushforward measures for every measurable class statistic. -/
theorem map_hermitianCauchyMeasure_classStatistic {β : Type*} [MeasurableSpace β]
    (s : ℝ) (N : ℕ) (hs : 0<s) (f : HermitianMatrix N → β)
    (hf : Measurable f) (hclass : HermitianClassFunction f) :
    Measure.map f (hermitianCauchyMeasure s N hs) =
      Measure.map (fun x : Fin N → ℝ => f (hermitianDiagonal x)) (cauchyEigenvalueMeasure s N hs) := by
  have hdiag : Measurable (fun x : Fin N → ℝ => f (hermitianDiagonal x)) :=
    hf.comp (measurable_hermitianDiagonal N)
  ext S hS
  rw [Measure.map_apply hf hS,Measure.map_apply hdiag hS]
  let G : HermitianMatrix N → ℝ≥0∞ := fun H => S.indicator (fun _ => 1) (f H)
  have hG : Measurable G := (measurable_const.indicator hS).comp hf
  have hcG : HermitianClassFunction G := by
    intro U H
    dsimp only [G]
    rw [hclass U H]
  have hi := lintegral_hermitianCauchyMeasure_eq_eigenvalue s N hs G hG hcG
  rw [←lintegral_indicator_one (hf hS),←lintegral_indicator_one (hdiag hS)]
  exact hi

theorem hermitianCauchyMeasure_mass (s : ℝ) (N : ℕ) (hs : 0<s) :
    hermitianCauchyMeasure s N hs Set.univ=1 := by
  have hi := lintegral_hermitianCauchyMeasure_eq_eigenvalue s N hs
    (fun _ => 1) measurable_const (by intro U H; rfl)
  simpa only [lintegral_const,one_mul,measure_univ] using hi

instance hermitianCauchyMeasure_isProbabilityMeasure (s : ℝ) (N : ℕ) (hs : 0<s) :
    IsProbabilityMeasure (hermitianCauchyMeasure s N hs) where
  measure_univ := hermitianCauchyMeasure_mass s N hs

theorem integrable_hermitianCauchyMeasure_class_iff {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (s : ℝ) (N : ℕ) (hs : 0<s) (f : HermitianMatrix N → E)
    (hf : Measurable f) (hclass : HermitianClassFunction f) :
    Integrable f (hermitianCauchyMeasure s N hs) ↔
      Integrable (fun x : Fin N → ℝ => f (hermitianDiagonal x)) (cauchyEigenvalueMeasure s N hs) := by
  have hmap := map_hermitianCauchyMeasure_classStatistic s N hs f hf hclass
  have hdiag : Measurable (fun x : Fin N → ℝ => f (hermitianDiagonal x)) :=
    hf.comp (measurable_hermitianDiagonal N)
  calc
    _ ↔ Integrable (id : E → E) (Measure.map f (hermitianCauchyMeasure s N hs)) :=
      (integrable_map_measure stronglyMeasurable_id.aestronglyMeasurable hf.aemeasurable).symm
    _ ↔ Integrable (id : E → E)
        (Measure.map (fun x : Fin N → ℝ => f (hermitianDiagonal x)) (cauchyEigenvalueMeasure s N hs)) := by rw [hmap]
    _ ↔ _ := integrable_map_measure stronglyMeasurable_id.aestronglyMeasurable hdiag.aemeasurable

/-- Total Bochner integral transport. Integrability on either side is
separately characterized by the preceding equivalence. -/
theorem integral_hermitianCauchyMeasure_class {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (s : ℝ) (N : ℕ) (hs : 0<s) (f : HermitianMatrix N → E)
    (hf : Measurable f) (hclass : HermitianClassFunction f) :
    (∫ H,f H ∂hermitianCauchyMeasure s N hs) =
      ∫ x : Fin N → ℝ,f (hermitianDiagonal x) ∂cauchyEigenvalueMeasure s N hs := by
  have hmap := map_hermitianCauchyMeasure_classStatistic s N hs f hf hclass
  have hdiag : Measurable (fun x : Fin N → ℝ => f (hermitianDiagonal x)) :=
    hf.comp (measurable_hermitianDiagonal N)
  calc
    _ = ∫ y : E,y ∂Measure.map f (hermitianCauchyMeasure s N hs) :=
      (integral_map hf.aemeasurable stronglyMeasurable_id.aestronglyMeasurable).symm
    _ = ∫ y : E,y ∂Measure.map (fun x : Fin N → ℝ => f (hermitianDiagonal x)) (cauchyEigenvalueMeasure s N hs) := by rw [hmap]
    _ = _ := integral_map hdiag.aemeasurable stronglyMeasurable_id.aestronglyMeasurable

end CauchyMoments
end
