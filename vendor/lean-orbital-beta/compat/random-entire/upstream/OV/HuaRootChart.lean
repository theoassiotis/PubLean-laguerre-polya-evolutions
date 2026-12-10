module

public import OV.LaguerreChangeVariables

/-! # Neretin's real Hua coordinate chart

v_i=xi_i/(1+x_i^2), u=eta-sum_i x_i*v_i. The image is a
positive orthant in v times the full real line in u.
-/

@[expose] public section

open Matrix Finset Set MeasureTheory
open scoped ENNReal

namespace OV.Orbital

noncomputable def huaRootMap {N : ℕ} (x : Tuple N) (y : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  Fin.snoc (fun i => reverseRootMap x y i.castSucc / (1 + (x.x i)^2))
    (reverseRootMap x y (Fin.last N) - ∑ i, x.x i * (reverseRootMap x y i.castSucc / (1 + (x.x i)^2)))

def HuaDomain (N : ℕ) : Set (Fin (N + 1) → ℝ) := {r | ∀ i : Fin N, 0 < r i.castSucc}

theorem huaRootMap_pos {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x)
    (y : Fin (N + 1) → ℝ) (hy : y ∈ UpperGapCoordinates x) : huaRootMap x y ∈ HuaDomain N := by
  intro i
  simpa only [huaRootMap, Fin.snoc_castSucc] using
    div_pos (reverseRootMap_positive_residues x hx y hy i) (by positivity : 0 < 1 + (x.x i)^2)

theorem huaRootMap_injOn {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x) :
    InjOn (huaRootMap x) (UpperGapCoordinates x) := by
  intro y hy z hz he
  apply reverseRootMap_injOn x hx hy hz
  have hr (i : Fin N) : reverseRootMap x y i.castSucc = reverseRootMap x z i.castSucc := by
    have hi := congrFun he i.castSucc
    simp only [huaRootMap, Fin.snoc_castSucc] at hi
    exact (div_left_inj' (by positivity : (1 + (x.x i)^2) ≠ 0)).mp hi
  have ht := congrFun he (Fin.last N)
  simp only [huaRootMap, Fin.snoc_last, hr] at ht
  funext j
  induction j using Fin.lastCases with
  | last => linarith
  | cast i => exact hr i

theorem huaRootMap_image {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x) :
    huaRootMap x '' UpperGapCoordinates x = HuaDomain N := by
  ext r
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact huaRootMap_pos x hx y hy
  · intro hr
    let ξ (i : Fin N) := (1 + (x.x i)^2) * r i.castSucc
    have hξ (i) : 0 < ξ i := mul_pos (by positivity) (hr i)
    let η := r (Fin.last N) + ∑ i, x.x i * r i.castSucc
    let y := borderedRoots x hx ξ hξ η
    have hd (i : Fin N) : ξ i / (1 + (x.x i)^2) = r i.castSucc :=
      mul_div_cancel_left₀ _ (by positivity)
    refine ⟨y.x, (borderedRoots_spec x hx ξ hξ η).1, ?_⟩
    have he := reverseRootMap_borderedRoots x hx ξ hξ η
    change reverseRootMap x y.x = _ at he
    unfold huaRootMap
    rw [he]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, hd]
    funext j
    induction j using Fin.lastCases <;> simp [η]

noncomputable def huaCoordinateMatrix {N : ℕ} (x : Fin N → ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of (fun i j => Fin.lastCases
    (Fin.lastCases 1 (fun j => -x j / (1 + (x j)^2)) j)
    (fun i => if j = i.castSucc then (1 + (x i)^2)⁻¹ else 0) i)

theorem det_huaCoordinateMatrix {N : ℕ} (x : Fin N → ℝ) :
    (huaCoordinateMatrix x).det = ∏ i, (1 + (x i)^2)⁻¹ := by
  have hrow (i : Fin N) : huaCoordinateMatrix x i.castSucc (Fin.last N) = 0 := by
    have hi : Fin.last N ≠ i.castSucc := by
      intro h; have hh := congrArg (fun j : Fin (N + 1) => j.val) h
      simp only [Fin.val_last, Fin.val_castSucc] at hh
      have := i.isLt; omega
    simp [huaCoordinateMatrix, hi]
  have hlast : huaCoordinateMatrix x (Fin.last N) (Fin.last N) = 1 := by simp [huaCoordinateMatrix]
  rw [Matrix.det_succ_column _ (Fin.last N), Finset.sum_eq_single (Fin.last N)]
  · rw [hlast, mul_one]
    have hsign : (-1 : ℝ)^((Fin.last N).val + (Fin.last N).val) = 1 := by
      rw [Fin.val_last, pow_add, ← mul_pow]; norm_num
    rw [hsign, one_mul]
    have hm : (huaCoordinateMatrix x).submatrix (Fin.last N).succAbove (Fin.last N).succAbove =
        Matrix.diagonal (fun i => (1 + (x i)^2)⁻¹) := by
      ext i j
      simp [huaCoordinateMatrix, Matrix.diagonal_apply, eq_comm]
    rw [hm, Matrix.det_diagonal]
  · intro i _ hi
    induction i using Fin.lastCases with
    | last => exact (hi rfl).elim
    | cast i => rw [hrow]; simp
  · simp

noncomputable def huaCoordinateLinear {N : ℕ} (x : Fin N → ℝ) :
    (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ) :=
  (Matrix.toLin' (huaCoordinateMatrix x)).toContinuousLinearMap

theorem huaCoordinateLinear_apply {N : ℕ} (x : Fin N → ℝ) (r : Fin (N + 1) → ℝ) :
    huaCoordinateLinear x r = Fin.snoc (fun i => r i.castSucc / (1 + (x i)^2))
      (r (Fin.last N) - ∑ i, x i * (r i.castSucc / (1 + (x i)^2))) := by
  funext i
  induction i using Fin.lastCases with
  | last =>
    simp [huaCoordinateLinear, Matrix.toLin'_apply, huaCoordinateMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_castSucc, div_eq_mul_inv, Finset.sum_neg_distrib, sub_eq_add_neg, mul_comm, mul_left_comm, add_comm]
  | cast i =>
    simp [huaCoordinateLinear, Matrix.toLin'_apply, huaCoordinateMatrix, Matrix.mulVec, dotProduct,
      div_eq_mul_inv, mul_comm]

noncomputable def huaRootDerivative {N : ℕ} (x : Tuple N) (y : Fin (N + 1) → ℝ) :
    (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ) :=
  (huaCoordinateLinear x.x).comp (reverseRootDerivative x y)

theorem hasFDerivAt_huaRootMap {N : ℕ} (x : Tuple N) (y : Fin (N + 1) → ℝ) :
    HasFDerivAt (huaRootMap x) (huaRootDerivative x y) y := by
  have he : huaRootMap x = huaCoordinateLinear x.x ∘ reverseRootMap x := by
    funext y
    exact (huaCoordinateLinear_apply x.x (reverseRootMap x y)).symm
  rw [he]
  exact (huaCoordinateLinear x.x).hasFDerivAt.comp y (hasFDerivAt_reverseRootMap x y)

theorem abs_det_huaRootDerivative {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x)
    (y : Fin (N + 1) → ℝ) (hy : y ∈ UpperGapCoordinates x) :
    |(huaRootDerivative x y).det| =
      |(Matrix.vandermonde y).det| / (|(Matrix.vandermonde x.x).det| * ∏ i, (1 + (x.x i)^2)) := by
  have he : (huaRootDerivative x y).det =
      (huaCoordinateLinear x.x).det * (reverseRootDerivative x y).det := LinearMap.det_comp _ _
  rw [he, abs_mul, abs_det_reverseRootDerivative x hx y hy]
  unfold huaCoordinateLinear
  rw [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin', det_huaCoordinateMatrix,
    Finset.prod_inv_distrib, abs_inv, abs_of_pos (Finset.prod_pos (fun _ _ => by positivity))]
  simp only [div_eq_mul_inv, _root_.mul_inv_rev]
  ring

theorem lintegral_huaRootMap {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x)
    (g : (Fin (N + 1) → ℝ) → ℝ≥0∞) :
    ∫⁻ r in HuaDomain N, g r = ∫⁻ y in UpperGapCoordinates x,
      ENNReal.ofReal (|(Matrix.vandermonde y).det| /
        (|(Matrix.vandermonde x.x).det| * ∏ i, (1 + (x.x i)^2))) * g (huaRootMap x y) := by
  have he := lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ := (volume : Measure (Fin (N + 1) → ℝ))) (isOpen_upperGapCoordinates x).measurableSet
    (fun y _ => (hasFDerivAt_huaRootMap x y).hasFDerivWithinAt) (huaRootMap_injOn x hx) g
  rw [huaRootMap_image x hx] at he
  rw [he]
  apply setLIntegral_congr_fun (isOpen_upperGapCoordinates x).measurableSet
  intro y hy
  dsimp only
  rw [abs_det_huaRootDerivative x hx y hy]

end OV.Orbital
