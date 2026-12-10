import ISDE.Finite.InterlacingIndicator
import ISDE.Finite.IntertwiningDeterminant
import ISDE.Finite.PositiveAndreief

/-! The two ordered integration steps in equations (101)–(104) of
arXiv:2408.00717v2. With the positive step convention the common factor
`(-1)^N` cancels from the two signed determinants in the source. -/

open MeasureTheory Set
open scoped BigOperators

namespace ISDE.Finite

open InterlacingDiffusions (determinantKernel)

private theorem integrable_mul_upperStep {f : ℝ → ℝ} (a : ℝ)
    (hf : Integrable f (volume.restrict (Ioi (0 : ℝ)))) :
    Integrable (fun y => f y * (if a < y then 1 else 0)) (volume.restrict (Ioi (0 : ℝ))) := by
  convert hf.integrableOn.integrable_indicator (s := Ioi a) measurableSet_Ioi using 1
  funext y
  by_cases hy : a < y <;> simp [hy]

/-- The left side of (101) after Andréief. The last column is one by the
normalization of the upper scalar transition density. -/
theorem integral_upperDeterminant_interlaces {N : ℕ}
    (p : ℝ → ℝ → ℝ) (x : Fin (N+1) → ℝ) (z : Fin N → ℝ)
    (hz : Antitone z) (hz0 : ∀ j, 0 ≤ z j)
    (hint : ∀ i, IntegrableOn (p (x i)) (Ioi (0 : ℝ)))
    (hmass : ∀ i, (∫ y in Ioi (0 : ℝ), p (x i) y) = 1) :
    (∫ y : Fin (N+1) → ℝ, determinantKernel p x y *
      (if (∀ j : Fin N, y j.succ ≤ z j ∧ z j ≤ y j.castSucc) then 1 else 0)
      ∂positiveChamberLebesgue (N+1)) =
      augmentedTailDeterminant (fun i j => ∫ y in Ioi (z j), p (x i) y) := by
  let g (j : Fin (N+1)) (y : ℝ) : ℝ :=
    Fin.lastCases 1 (fun k => if z k < y then 1 else 0) j
  have hg (j : Fin (N+1)) (y : Fin (N+1) → ℝ) (k : Fin (N+1)) :
      interlacingIndicatorMatrix z y j k = g j (y k) := rfl
  have hfg (i j : Fin (N+1)) :
      Integrable (fun y => p (x i) y * g j y) (volume.restrict (Ioi (0 : ℝ))) := by
    induction j using Fin.lastCases with
    | last => simpa [g, IntegrableOn] using hint i
    | cast j => simpa [g] using integrable_mul_upperStep (z j) (hint i)
  calc
    _ = ∫ y : Fin (N+1) → ℝ,
        (Matrix.of fun i j => p (x i) (y j)).det * (Matrix.of fun j k => g j (y k)).det
        ∂positiveChamberLebesgue (N+1) := by
      apply integral_congr_ae
      filter_upwards [ae_positiveChamberLebesgue_avoids (n := N+1) z] with y ⟨hy, hne⟩
      change (Matrix.of fun i j => p (x i) (y j)).det * _ = _
      rw [← det_interlacingIndicatorMatrix_eq_weak_of_cross_ne z y hz hy (fun j k => (hne k j).symm)]
      rfl
    _ = _ := by
      rw [integral_positiveAndreief (fun i y => p (x i) y) g hfg, augmentedTailDeterminant]
      congr 1
      ext i j
      induction j using Fin.lastCases with
      | last => simpa [g] using hmass i
      | cast j =>
        rw [Matrix.of_apply, augmentedTailMatrix_apply_castSucc]
        change (∫ y in Ioi (0 : ℝ), p (x i) y * g j.castSucc y) = _
        have hstep : (fun y => p (x i) y * g j.castSucc y) = (Ioi (z j)).indicator (p (x i)) := by
          funext y
          by_cases hy : z j < y <;> simp [g, hy]
        rw [hstep, integral_indicator measurableSet_Ioi,
          Measure.restrict_restrict_of_subset (Ioi_subset_Ioi (hz0 j))]

private theorem mul_lowerStep_eq_indicator (f : ℝ → ℝ) (a : ℝ) :
    (fun y => (if y < a then 1 else 0) * f y) = (Iio a).indicator f := by
  funext y
  by_cases hy : y < a <;> simp [hy]

private theorem integrable_mul_lowerStep {f : ℝ → ℝ} (a : ℝ)
    (hf : IntegrableOn f (Ioo 0 a)) :
    Integrable (fun y => (if y < a then 1 else 0) * f y) (volume.restrict (Ioi (0 : ℝ))) := by
  rw [mul_lowerStep_eq_indicator, integrable_indicator_iff measurableSet_Iio,
    IntegrableOn, Measure.restrict_restrict measurableSet_Iio, inter_comm (Iio a), Ioi_inter_Iio]
  exact hf

private theorem integral_mul_lowerStep (f : ℝ → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (∫ y in Ioi (0 : ℝ), (if y < a then 1 else 0) * f y) = ∫ y in 0..a, f y := by
  rw [mul_lowerStep_eq_indicator, integral_indicator measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio, intervalIntegral.integral_of_le ha,
    integral_Ioc_eq_integral_Ioo, inter_comm (Iio a), Ioi_inter_Iio]

set_option maxHeartbeats 1000000 in
/-- The right side of (101). This is expansion along the virtual row,
Andréief in the lower rank, then recombination along the last column. -/
theorem integral_interlaces_lowerDeterminant {N : ℕ}
    (p : ℝ → ℝ → ℝ) (x : Fin (N+1) → ℝ) (z : Fin N → ℝ)
    (hx : Antitone x) (hx0 : ∀ i, 0 ≤ x i)
    (hint : ∀ i j, IntervalIntegrable (fun y => p y (z j)) volume 0 (x i)) :
    (∫ y : Fin N → ℝ,
      (if (∀ j : Fin N, x j.succ ≤ y j ∧ y j ≤ x j.castSucc) then 1 else 0) *
      determinantKernel p y z ∂positiveChamberLebesgue N) =
      augmentedTailDeterminant (fun i j => ∫ y in 0..x i, p y (z j)) := by
  classical
  let f (k : Fin (N+1)) (i : Fin N) (y : ℝ) : ℝ := if y < x (k.succAbove i) then 1 else 0
  let g (j : Fin N) (y : ℝ) : ℝ := p y (z j)
  let a : Fin (N+1) → Fin N → ℝ := fun i j => ∫ y in 0..x i, p y (z j)
  let F (k : Fin (N+1)) (y : Fin N → ℝ) : ℝ :=
    (Matrix.of fun i j => f k i (y j)).det * (Matrix.of fun i j => g i (y j)).det
  have hfg (k : Fin (N+1)) (i j : Fin N) :
      Integrable (fun y => f k i y * g j y) (volume.restrict (Ioi (0 : ℝ))) :=
    integrable_mul_lowerStep _ <| (hint (k.succAbove i) j).1.mono Ioo_subset_Ioc_self le_rfl
  have hminor (k : Fin (N+1)) (y : Fin N → ℝ) :
      ((interlacingIndicatorMatrix y x).submatrix (Fin.last N).succAbove k.succAbove).det =
        (Matrix.of fun i j => f k i (y j)).det := by
    rw [← Matrix.det_transpose]
    congr 1
    ext i j
    simp [f]
  have hkernel (y : Fin N → ℝ) : determinantKernel p y z =
      (Matrix.of fun i j => g i (y j)).det := by
    rw [determinantKernel, ← Matrix.det_transpose]
    rfl
  calc
    _ = ∫ y : Fin N → ℝ, ∑ k : Fin (N+1), (-1 : ℝ) ^ (N + k.val) * F k y
        ∂positiveChamberLebesgue N := by
      apply integral_congr_ae
      filter_upwards [ae_positiveChamberLebesgue_avoids (n := N) x] with y ⟨hy, hne⟩
      rw [← det_interlacingIndicatorMatrix_eq_weak_of_cross_ne y x hy hx hne,
        Matrix.det_succ_row _ (Fin.last N), Finset.sum_mul, hkernel]
      simp only [Fin.val_last, interlacingIndicatorMatrix_last, mul_one, hminor, F, mul_assoc]
    _ = ∑ k : Fin (N+1), (-1 : ℝ) ^ (N+k.val) *
        (augmentedTailMatrix a |>.submatrix k.succAbove (Fin.last N).succAbove).det := by
      rw [integral_finsetSum (s := Finset.univ)
        (fun k _ => (integrable_positiveAndreief (f k) g (hfg k)).const_mul _)]
      apply Finset.sum_congr rfl
      intro k _
      rw [integral_const_mul]
      rw [integral_positiveAndreief (f k) g (hfg k)]
      congr 2
      ext i j
      simp only [Matrix.of_apply, Matrix.submatrix_apply, Fin.succAbove_last,
        augmentedTailMatrix_apply_castSucc]
      exact integral_mul_lowerStep _ (hx0 (k.succAbove i))
    _ = _ := by
      rw [augmentedTailDeterminant, Matrix.det_succ_column _ (Fin.last N)]
      simp only [Fin.val_last, augmentedTailMatrix_apply_last, mul_one, add_comm, a]

/-- Equation (101) from the one-dimensional tail derivative (103).
Only the local integrability, continuity at the starting endpoints, and
normalization used in the proof are assumed. -/
theorem weighted_integral_interlacing_eq_of_tailDerivative {N : ℕ} (η t : ℝ)
    (pUpper pLower : ℝ → ℝ → ℝ) (x : Fin (N+1) → ℝ) (z : Fin N → ℝ)
    (hx : Antitone x) (hz : Antitone z) (hx0 : ∀ i, 0 ≤ x i) (hz0 : ∀ j, 0 ≤ z j)
    (hupper : ∀ i, IntegrableOn (pUpper (x i)) (Ioi (0 : ℝ)))
    (hmass : ∀ i, (∫ y in Ioi (0 : ℝ), pUpper (x i) y) = 1)
    (hlower : ∀ i j, IntervalIntegrable (fun y => pLower y (z j)) volume 0 (x i))
    (hcont : ∀ i j, ContinuousOn (fun a => ∫ y in Ioi (z j), pUpper a y) (Icc 0 (x i)))
    (hderiv : ∀ i j, ∀ a ∈ Ioo 0 (x i),
      HasDerivAt (fun b => ∫ y in Ioi (z j), pUpper b y)
        (Real.exp ((-η / 2 - (N : ℝ)) * t) * pLower a (z j)) a) :
    (∫ y : Fin (N+1) → ℝ, Real.exp (-vandermondeEigenvalue η (N+1) * t) *
      (determinantKernel pUpper x y *
        (if (∀ j : Fin N, y j.succ ≤ z j ∧ z j ≤ y j.castSucc) then 1 else 0))
      ∂positiveChamberLebesgue (N+1)) =
    (∫ y : Fin N → ℝ, Real.exp (-vandermondeEigenvalue η N * t) *
      ((if (∀ j : Fin N, x j.succ ≤ y j ∧ y j ≤ x j.castSucc) then 1 else 0) *
        determinantKernel pLower y z) ∂positiveChamberLebesgue N) := by
  rw [integral_const_mul, integral_const_mul, integral_upperDeterminant_interlaces pUpper x z
    hz hz0 hupper hmass, integral_interlaces_lowerDeterminant pLower x z hx hx0 hlower]
  apply weighted_augmentedTailDeterminant_eq η t (fun j => ∫ y in Ioi (z j), pUpper 0 y)
  intro i j
  have h := neg_integral_scalarDensity_eq_tail_sub η N t (z j) (x i) (hx0 i)
    (hcont i j) (hderiv i j) (hlower i j)
  linarith

end ISDE.Finite
