module

public import MatrixBougerol.ChamberReversal
public import MatrixBougerol.ScalarWeight
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FunProp

/-! # Literal Hua–Pickrell eigenvalue weights and chamber reversal

The measures in this file are unnormalized density measures. The reversal
adapter is valid for all complex parameters, without claiming integrability
or a probability normalization outside the paper's parameter range.
-/

@[expose] public section

open Matrix MeasureTheory
open scoped BigOperators ENNReal

namespace MatrixBougerol
namespace ChamberDensity

def increasingChamber (N : ℕ) : Set (Fin N → ℝ) := {x | Monotone x}
def decreasingChamber (N : ℕ) : Set (Fin N → ℝ) := {x | Antitone x}

/-- The paper's literal product, with increasing index order. -/
noncomputable def vandermonde {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  ∏ i, ∏ j ∈ Finset.Ioi i, (x j - x i)

theorem vandermonde_eq_det {N : ℕ} (x : Fin N → ℝ) :
    vandermonde x = (Matrix.vandermonde x).det := (Matrix.det_vandermonde x).symm

theorem vandermonde_sq_reverse {N : ℕ} (x : Fin N → ℝ) :
    vandermonde (reverseCoordinates x) ^ 2 = vandermonde x ^ 2 := by
  have he : Matrix.vandermonde (reverseCoordinates x) =
      (Matrix.vandermonde x).submatrix Fin.revPerm (Equiv.refl _) := by
    ext i j
    rfl
  have ha := Matrix.abs_det_submatrix_equiv_equiv Fin.revPerm (Equiv.refl (Fin N)) (Matrix.vandermonde x)
  rw [← he] at ha
  rw [vandermonde_eq_det, vandermonde_eq_det, ← sq_abs, ha, sq_abs]

/-- Equation (5)'s beta=2 real density, before its normalizing constant. -/
noncomputable def eigenvalueWeight (s : ℂ) (N : ℕ) (x : Fin N → ℝ) : ℝ :=
  vandermonde x ^ 2 * ∏ i, scalarWeight s N (x i)

theorem eigenvalueWeight_nonneg (s : ℂ) (N : ℕ) (x : Fin N → ℝ) :
    0 ≤ eigenvalueWeight s N x :=
  mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun i _ => (scalarWeight_pos s N (x i)).le)

theorem eigenvalueWeight_reverse (s : ℂ) (N : ℕ) (x : Fin N → ℝ) :
    eigenvalueWeight s N (reverseCoordinates x) = eigenvalueWeight s N x := by
  rw [eigenvalueWeight, eigenvalueWeight, vandermonde_sq_reverse, prod_reverseCoordinates]

theorem continuous_vandermonde (N : ℕ) : Continuous (@vandermonde N) := by
  change Continuous (fun x : Fin N → ℝ => ∏ i, ∏ j ∈ Finset.Ioi i, (x j - x i))
  fun_prop

theorem continuous_eigenvalueWeight (s : ℂ) (N : ℕ) : Continuous (eigenvalueWeight s N) := by
  apply (continuous_vandermonde N).pow 2 |>.mul
  exact continuous_finsetProd _ fun i _ => (continuous_scalarWeight s N).comp (continuous_apply i)

theorem measurableSet_increasingChamber (N : ℕ) : MeasurableSet (increasingChamber N) := by
  have he : increasingChamber N = ⋂ i : Fin N, ⋂ j : Fin N, {x | i ≤ j → x i ≤ x j} := by
    ext x
    simp [increasingChamber, Monotone]
  rw [he]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro j
  by_cases h : i ≤ j
  · simpa only [h, true_implies] using measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)
  · simp [h]

theorem preimage_increasingChamber_reverse (N : ℕ) :
    reverseCoordinates ⁻¹' increasingChamber N = decreasingChamber N := by
  ext x
  exact monotone_reverseCoordinates_iff x

theorem measurableSet_decreasingChamber (N : ℕ) : MeasurableSet (decreasingChamber N) := by
  rw [← preimage_increasingChamber_reverse]
  exact (measurePreserving_reverseCoordinates N).measurable (measurableSet_increasingChamber N)

theorem map_decreasingChamber_volume (N : ℕ) :
    ((volume : Measure (Fin N → ℝ)).restrict (decreasingChamber N)).map reverseCoordinates =
      volume.restrict (increasingChamber N) := by
  rw [← preimage_increasingChamber_reverse, ← Measure.restrict_map
    (measurePreserving_reverseCoordinates N).measurable (measurableSet_increasingChamber N),
    (measurePreserving_reverseCoordinates N).map_eq]

/-- Unnormalized equation-(5) density on the increasing chamber. -/
noncomputable def increasingWeightMeasure (s : ℂ) (N : ℕ) : Measure (Fin N → ℝ) :=
  (volume.restrict (increasingChamber N)).withDensity (fun x => ENNReal.ofReal (eigenvalueWeight s N x))

/-- The same literal density on the decreasing chamber used in OV. -/
noncomputable def decreasingWeightMeasure (s : ℂ) (N : ℕ) : Measure (Fin N → ℝ) :=
  (volume.restrict (decreasingChamber N)).withDensity (fun x => ENNReal.ofReal (eigenvalueWeight s N x))

theorem map_decreasingWeightMeasure (s : ℂ) (N : ℕ) :
    (decreasingWeightMeasure s N).map reverseCoordinates = increasingWeightMeasure s N := by
  let w := fun x : Fin N → ℝ => ENNReal.ofReal (eigenvalueWeight s N x)
  have hw : Measurable w := (continuous_eigenvalueWeight s N).measurable.ennreal_ofReal
  have hr := (measurePreserving_reverseCoordinates N).measurable
  have hwr (x : Fin N → ℝ) : w (reverseCoordinates x) = w x := by
    dsimp only [w]
    rw [eigenvalueWeight_reverse]
  apply Measure.ext
  intro t ht
  rw [Measure.map_apply hr ht]
  change ((volume.restrict (decreasingChamber N)).withDensity w) (reverseCoordinates ⁻¹' t) =
    ((volume.restrict (increasingChamber N)).withDensity w) t
  rw [withDensity_apply _ (hr ht), withDensity_apply _ ht]
  have hmap : (∫⁻ x, t.indicator w x ∂volume.restrict (increasingChamber N)) =
        ∫⁻ x, t.indicator w (reverseCoordinates x) ∂volume.restrict (decreasingChamber N) := by
    rw [← map_decreasingChamber_volume, lintegral_map (hw.indicator ht) hr]
  rw [← lintegral_indicator (hr ht), ← lintegral_indicator ht, hmap]
  apply lintegral_congr
  intro x
  by_cases h : reverseCoordinates x ∈ t <;> simp [h, hwr]

theorem map_scaled_decreasingWeightMeasure (s : ℂ) (N : ℕ) (c : ℝ≥0∞) :
    (c • decreasingWeightMeasure s N).map reverseCoordinates = c • increasingWeightMeasure s N := by
  rw [Measure.map_smul _ (measurePreserving_reverseCoordinates N).measurable.aemeasurable,
    map_decreasingWeightMeasure]

end ChamberDensity
end MatrixBougerol
