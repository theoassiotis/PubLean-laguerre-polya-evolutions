module

public import MatrixBougerol.HuaPickrellMatrixMeasure
public import MatrixBougerol.HuaPickrellOrderedMeasure
import Mathlib.Tactic.FieldSimp

/-!
# Hua–Pickrell matrix and increasing-chamber transport

The independently normalized matrix law and the weak increasing-chamber
law have identical measurable nonnegative class-observable integrals.
The full labeled tuple is partitioned into permutation chambers; density
vanishing at collisions handles the strict/weak boundary pointwise.
No ordered-eigenvalue map is introduced or assumed.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace MatrixBougerol.HuaPickrellSpectralTransport

open ChamberDensity HuaPickrellIntegrability HuaPickrellMatrix HuaPickrellOrdered

theorem orderedDensity_eq_factorial_mul_labeled (s : ℂ) (N : ℕ)
    (hs : (-1 / 2 : ℝ) < s.re) (x : Fin N → ℝ) :
    orderedDensity s N hs x = (N.factorial : ℝ) * labeledEigenvalueDensity s N hs x := by
  rw [orderedDensity, orderedNormalizer_eq_div, labeledEigenvalueDensity]
  field_simp [(integral_eigenvalueWeight_pos s N hs).ne',
    (show (N.factorial : ℝ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero N)]

theorem lintegral_labeledDensity_eq_factorial_mul_increasing (s : ℂ) (N : ℕ)
    (hs : (-1 / 2 : ℝ) < s.re) (G : (Fin N → ℝ) → ℝ≥0∞)
    (hperm : ∀ (σ : Equiv.Perm (Fin N)) x, G (x ∘ σ) = G x) :
    (∫⁻ x : Fin N → ℝ, ENNReal.ofReal (labeledEigenvalueDensity s N hs x) * G x) =
      (N.factorial : ℝ≥0∞) *
        ∫⁻ x in increasingChamber N, ENNReal.ofReal (labeledEigenvalueDensity s N hs x) * G x := by
  let W : (Fin N → ℝ) → ℝ≥0∞ :=
    fun x => ENNReal.ofReal (labeledEigenvalueDensity s N hs x) * G x
  have hWperm (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) : W (x ∘ σ) = W x := by
    dsimp only [W, labeledEigenvalueDensity]
    rw [eigenvalueWeight_comp_perm, hperm]
  have hWzero (x : Fin N → ℝ) (hx : ¬Function.Injective x) : W x = 0 := by
    dsimp only [W, labeledEigenvalueDensity]
    rw [eigenvalueWeight_zero_of_not_injective s N x hx, zero_div,
      ENNReal.ofReal_zero, zero_mul]
  have hboundary :
      (∫⁻ x in increasingChamber N, W x) =
        ∫⁻ x in CauchyMoments.ascendingChamber N, W x := by
    rw [← lintegral_indicator (measurableSet_increasingChamber N),
      ← lintegral_indicator (CauchyMoments.measurableSet_ascendingChamber N)]
    apply lintegral_congr
    intro x
    by_cases hm : Monotone x
    · by_cases hi : Function.Injective x
      · have hstrict : StrictMono x := hm.strictMono_iff_injective.mpr hi
        exact (Set.indicator_of_mem hm _).trans (Set.indicator_of_mem hstrict _).symm
      · have hstrict : ¬StrictMono x := fun h => hi h.injective
        rw [Set.indicator_of_mem (show x ∈ increasingChamber N from hm),
          Set.indicator_of_notMem (show x ∉ CauchyMoments.ascendingChamber N from hstrict),
          hWzero x hi]
    · have hstrict : ¬StrictMono x := fun h => hm h.monotone
      rw [Set.indicator_of_notMem (show x ∉ increasingChamber N from hm),
        Set.indicator_of_notMem (show x ∉ CauchyMoments.ascendingChamber N from hstrict)]
  change (∫⁻ x, W x) = (N.factorial : ℝ≥0∞) * ∫⁻ x in increasingChamber N, W x
  rw [hboundary]
  exact CauchyMoments.lintegral_symmetric_eq_factorial_mul_ascendingChamber W hWperm hWzero

/-- Equations (4) and (5) agree on every measurable nonnegative matrix class
observable, with the paper's full complex-parameter range and weak chamber. -/
theorem lintegral_matrixMeasure_eq_ordered (s : ℂ) (N : ℕ)
    (hs : (-1 / 2 : ℝ) < s.re) (F : CauchyMoments.HermitianMatrix N → ℝ≥0∞)
    (hF : Measurable F) (hclass : CauchyMoments.HermitianClassFunction F) :
    (∫⁻ H, F H ∂matrixMeasure s N hs) =
      ∫⁻ x : Fin N → ℝ, F (CauchyMoments.hermitianDiagonal x) ∂orderedMeasure s N hs := by
  rw [lintegral_matrixMeasure_class s N hs F hF hclass]
  have hdiag : Measurable (fun x : Fin N → ℝ => F (CauchyMoments.hermitianDiagonal x)) :=
    hF.comp (CauchyMoments.measurable_hermitianDiagonal N)
  rw [labeledEigenvalueMeasure, lintegral_withDensity_eq_lintegral_mul _
    (continuous_labeledEigenvalueDensity s N hs).measurable.ennreal_ofReal hdiag,
    orderedMeasure, lintegral_withDensity_eq_lintegral_mul _
      (measurable_orderedDensity s N hs).ennreal_ofReal hdiag]
  dsimp only [Pi.mul_apply]
  rw [lintegral_labeledDensity_eq_factorial_mul_increasing s N hs _
    (fun σ x => hclass.diagonal_permutation x σ)]
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_congr
  intro x
  rw [orderedDensity_eq_factorial_mul_labeled,
    ENNReal.ofReal_mul (Nat.cast_nonneg N.factorial), ENNReal.ofReal_natCast,
    mul_assoc]

/-- Arbitrary measurable conjugacy-invariant statistics have the same
pushforward under the actual matrix law and the weak increasing-chamber law. -/
theorem map_matrixMeasure_classStatistic_eq_ordered {β : Type*} [MeasurableSpace β]
    (s : ℂ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s.re)
    (f : CauchyMoments.HermitianMatrix N → β)
    (hf : Measurable f) (hclass : CauchyMoments.HermitianClassFunction f) :
    (matrixMeasure s N hs).map f = (orderedMeasure s N hs).map
      (fun x : Fin N → ℝ => f (CauchyMoments.hermitianDiagonal x)) := by
  have hdiag : Measurable (fun x : Fin N → ℝ => f (CauchyMoments.hermitianDiagonal x)) :=
    hf.comp (CauchyMoments.measurable_hermitianDiagonal N)
  ext S hS
  rw [Measure.map_apply hf hS, Measure.map_apply hdiag hS]
  let G : CauchyMoments.HermitianMatrix N → ℝ≥0∞ := fun H => S.indicator (fun _ => 1) (f H)
  have hG : Measurable G := (measurable_const.indicator hS).comp hf
  have hcG : CauchyMoments.HermitianClassFunction G := by
    intro U H
    dsimp only [G]
    rw [hclass U H]
  have hi := lintegral_matrixMeasure_eq_ordered s N hs G hG hcG
  rw [← lintegral_indicator_one (hf hS), ← lintegral_indicator_one (hdiag hS)]
  exact hi

end MatrixBougerol.HuaPickrellSpectralTransport
