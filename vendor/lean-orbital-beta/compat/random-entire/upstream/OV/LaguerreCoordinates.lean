module

public import OV.ReverseRootDerivative

/-! # The linear residue rescaling for the Laguerre integral -/

@[expose] public section

open Matrix Finset

namespace OV.Orbital

noncomputable def laguerreCoordinateMatrix {N : ℕ} (x : Fin N → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of (fun i j => Fin.lastCases
    (Fin.lastCases 1 (fun j => -(x j)⁻¹) j)
    (fun i => if j = i.castSucc then (x i)⁻¹ else 0) i)

theorem det_laguerreCoordinateMatrix {N : ℕ} (x : Fin N → ℝ) :
    (laguerreCoordinateMatrix x).det = ∏ i, (x i)⁻¹ := by
  have hrow (i : Fin N) : laguerreCoordinateMatrix x i.castSucc (Fin.last N) = 0 := by
    have hi : Fin.last N ≠ i.castSucc := by
      intro h; have hh := congrArg (fun j : Fin (N + 1) => j.val) h
      simp only [Fin.val_last, Fin.val_castSucc] at hh
      have := i.isLt; omega
    simp [laguerreCoordinateMatrix, hi]
  have hlast : laguerreCoordinateMatrix x (Fin.last N) (Fin.last N) = 1 := by
    simp [laguerreCoordinateMatrix]
  rw [Matrix.det_succ_column _ (Fin.last N), Finset.sum_eq_single (Fin.last N)]
  · rw [hlast, mul_one]
    have hsign : (-1 : ℝ) ^ ((Fin.last N).val + (Fin.last N).val) = 1 := by
      rw [Fin.val_last, pow_add, ← mul_pow]; norm_num
    rw [hsign, one_mul]
    have hm : (laguerreCoordinateMatrix x).submatrix (Fin.last N).succAbove (Fin.last N).succAbove =
        Matrix.diagonal (fun i => (x i)⁻¹) := by
      ext i j
      simp [laguerreCoordinateMatrix, Matrix.diagonal_apply, eq_comm]
    rw [hm, Matrix.det_diagonal]
  · intro i _ hi
    induction i using Fin.lastCases with
    | last => exact (hi rfl).elim
    | cast i => rw [hrow]; simp
  · simp

noncomputable def laguerreCoordinateLinear {N : ℕ} (x : Fin N → ℝ) :
    (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ) :=
  (Matrix.toLin' (laguerreCoordinateMatrix x)).toContinuousLinearMap

theorem laguerreCoordinateLinear_apply {N : ℕ} (x : Fin N → ℝ) (r : Fin (N + 1) → ℝ) :
    laguerreCoordinateLinear x r =
      Fin.snoc (fun i : Fin N => r i.castSucc / x i)
        (r (Fin.last N) - ∑ i : Fin N, r i.castSucc / x i) := by
  funext i
  induction i using Fin.lastCases with
  | last =>
    simp [laguerreCoordinateLinear, Matrix.toLin'_apply, laguerreCoordinateMatrix,
      Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, div_eq_mul_inv, mul_comm,
      Finset.sum_neg_distrib, sub_eq_add_neg, add_comm]
  | cast i =>
    simp [laguerreCoordinateLinear, Matrix.toLin'_apply, laguerreCoordinateMatrix,
      Matrix.mulVec, dotProduct, div_eq_mul_inv, mul_comm]

noncomputable def laguerreRootDerivative {N : ℕ} (x : Tuple N) (y : Fin (N + 1) → ℝ) :
    (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ) :=
  (laguerreCoordinateLinear x.x).comp (reverseRootDerivative x y)

theorem hasFDerivAt_laguerreRootMap {N : ℕ} (x : Tuple N) (y : Fin (N + 1) → ℝ) :
    HasFDerivAt (laguerreRootMap x) (laguerreRootDerivative x y) y := by
  have he : laguerreRootMap x = laguerreCoordinateLinear x.x ∘ reverseRootMap x := by
    funext r
    exact (laguerreCoordinateLinear_apply x.x (reverseRootMap x r)).symm
  rw [he]
  exact (laguerreCoordinateLinear x.x).hasFDerivAt.comp y (hasFDerivAt_reverseRootMap x y)

theorem abs_det_laguerreRootDerivative {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x)
    (hx0 : ∀ i, 0 < x.x i) (y : Fin (N + 1) → ℝ) (hy : y ∈ PositiveUpperGapCoordinates x) :
    |(laguerreRootDerivative x y).det| =
      |(Matrix.vandermonde y).det| / (|(Matrix.vandermonde x.x).det| * ∏ i, x.x i) := by
  have hdet : (laguerreRootDerivative x y).det =
      (laguerreCoordinateLinear x.x).det * (reverseRootDerivative x y).det :=
    LinearMap.det_comp _ _
  rw [hdet, abs_mul, abs_det_reverseRootDerivative x hx y hy.1]
  unfold laguerreCoordinateLinear
  rw [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin', det_laguerreCoordinateMatrix,
    Finset.prod_inv_distrib, abs_inv, abs_of_pos (Finset.prod_pos (fun i _ => hx0 i))]
  simp only [div_eq_mul_inv, _root_.mul_inv_rev]
  ring

end OV.Orbital
