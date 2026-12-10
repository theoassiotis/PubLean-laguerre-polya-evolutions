module

public import OV.LaguerreCoordinates

/-! # Positive reverse interlacing substitution for Neretin's Laguerre integral -/

@[expose] public section

open Matrix MeasureTheory Set Finset
open scoped ENNReal

namespace OV.Orbital

theorem isOpen_upperGapCoordinates {N : ℕ} (x : Tuple N) : IsOpen (UpperGapCoordinates x) := by
  simp only [UpperGapCoordinates, ofPred_forall, ofPred_and]
  exact isOpen_iInter_of_finite (fun i =>
    (isOpen_lt continuous_const (continuous_apply i.castSucc)).inter
      (isOpen_lt (continuous_apply i.succ) continuous_const))

theorem isOpen_positiveUpperGapCoordinates {N : ℕ} (x : Tuple N) :
    IsOpen (PositiveUpperGapCoordinates x) := by
  unfold PositiveUpperGapCoordinates
  simp only [ofPred_and, ofPred_forall]
  exact (isOpen_upperGapCoordinates x).inter
    (isOpen_iInter_of_finite (fun j => isOpen_lt continuous_const (continuous_apply j)))

/-- The checked change of variables sends positive interlacing top rows
onto the full positive orthant. It is valid for all nonnegative test functions. -/
theorem lintegral_laguerreRootMap {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x)
    (hx0 : ∀ i, 0 < x.x i) (g : (Fin (N + 1) → ℝ) → ℝ≥0∞) :
    ∫⁻ u in {u : Fin (N + 1) → ℝ | ∀ j, 0 < u j}, g u =
      ∫⁻ y in PositiveUpperGapCoordinates x,
        ENNReal.ofReal (|(Matrix.vandermonde y).det| /
          (|(Matrix.vandermonde x.x).det| * ∏ i, x.x i)) * g (laguerreRootMap x y) := by
  have he := lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ := (volume : Measure (Fin (N + 1) → ℝ)))
    (isOpen_positiveUpperGapCoordinates x).measurableSet
    (fun y _ => (hasFDerivAt_laguerreRootMap x y).hasFDerivWithinAt)
    (laguerreRootMap_injOn x hx hx0) g
  rw [laguerreRootMap_image x hx hx0] at he
  rw [he]
  apply setLIntegral_congr_fun (isOpen_positiveUpperGapCoordinates x).measurableSet
  intro y hy
  dsimp only
  rw [abs_det_laguerreRootDerivative x hx hx0 y hy]

theorem laguerreRootMap_sum {N : ℕ} (x : Tuple N) (y : Fin (N + 1) → ℝ) :
    (∑ j, laguerreRootMap x y j) = (∑ j, y j) - ∑ i, x.x i := by
  rw [Fin.sum_univ_castSucc]
  simp only [laguerreRootMap, Fin.snoc_castSucc, Fin.snoc_last]
  simp only [reverseRootMap, Fin.snoc_last]
  ring

theorem laguerreRootMap_product {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x)
    (hx0 : ∀ i, 0 < x.x i) (y : Fin (N + 1) → ℝ) (hy : y ∈ UpperGapCoordinates x) :
    (∏ j, y j) = (∏ i, x.x i) * laguerreRootMap x y (Fin.last N) := by
  let z := upperGapTuple x y hy
  have he := bordered_roots_product x (reverseResidues x z) (traceIncrement x z)
    (fun i => (hx0 i).ne') z (borderedPolynomial_reverseResidues x hx.injective z)
  change (∏ j, y j) = _ at he
  have hr := reverseRootMap_of_tuple x z
  change reverseRootMap x y = _ at hr
  simpa only [laguerreRootMap, hr, Fin.snoc_castSucc, Fin.snoc_last] using he

end OV.Orbital
