module

public import OV.NeretinLaguerreIntegral
public import Mathlib.Data.Fin.Rev
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # Reciprocal reversal of positive interlacing tuples

The coordinate map is exactly x_i -> 1/x_(N-1-i); reversing the indices
keeps the paper's decreasing Weyl chamber convention. Zero coordinates are
excluded only on the positive integration domain, not by a new ensemble input.
-/

@[expose] public section

open MeasureTheory Set Finset Matrix
open scoped ENNReal

namespace OV.Orbital

noncomputable def reciprocalReverse {N : ℕ} (x : Fin N → ℝ) : Fin N → ℝ :=
  fun i => (x i.rev)⁻¹

@[simp] theorem reciprocalReverse_apply {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    reciprocalReverse x i = (x i.rev)⁻¹ := rfl

@[simp] theorem reciprocalReverse_involutive {N : ℕ} (x : Fin N → ℝ) :
    reciprocalReverse (reciprocalReverse x) = x := by
  funext i
  simp

theorem reciprocalReverse_injective (N : ℕ) :
    Function.Injective (@reciprocalReverse N) :=
  Function.Involutive.injective reciprocalReverse_involutive

theorem reciprocalReverse_pos {N : ℕ} (x : Fin N → ℝ) (hx : ∀ i, 0 < x i) :
    ∀ i, 0 < reciprocalReverse x i := fun i => inv_pos.mpr (hx i.rev)

theorem reciprocalReverse_antitone {N : ℕ} (x : Fin N → ℝ)
    (hx : Antitone x) (hx0 : ∀ i, 0 < x i) : Antitone (reciprocalReverse x) := by
  intro i j hij
  exact (inv_le_inv₀ (hx0 j.rev) (hx0 i.rev)).mpr (hx (Fin.rev_le_rev.mpr hij))

theorem reciprocalReverse_strictAnti {N : ℕ} (x : Fin N → ℝ)
    (hx : StrictAnti x) (hx0 : ∀ i, 0 < x i) : StrictAnti (reciprocalReverse x) := by
  intro i j hij
  exact (inv_lt_inv₀ (hx0 j.rev) (hx0 i.rev)).mpr (hx (Fin.rev_lt_rev.mpr hij))

noncomputable def reciprocalTuple {N : ℕ} (x : Tuple N) (hx0 : ∀ i, 0 < x.x i) : Tuple N :=
  ⟨reciprocalReverse x.x, reciprocalReverse_antitone x.x x.ordered hx0⟩

theorem reciprocalReverse_mem_positiveUpperGap {N : ℕ} (x : Tuple N)
    (hx0 : ∀ i, 0 < x.x i) (y : Fin (N + 1) → ℝ)
    (hy : y ∈ PositiveUpperGapCoordinates x) :
    reciprocalReverse y ∈ PositiveUpperGapCoordinates (reciprocalTuple x hx0) := by
  refine ⟨?_, reciprocalReverse_pos y hy.2⟩
  intro i
  change (x.x i.rev)⁻¹ < (y i.castSucc.rev)⁻¹ ∧
    (y i.succ.rev)⁻¹ < (x.x i.rev)⁻¹
  rw [Fin.rev_castSucc, Fin.rev_succ]
  exact ⟨(inv_lt_inv₀ (hx0 i.rev) (hy.2 i.rev.succ)).mpr (hy.1 i.rev).2,
    (inv_lt_inv₀ (hy.2 i.rev.castSucc) (hx0 i.rev)).mpr (hy.1 i.rev).1⟩

theorem reciprocalTuple_involutive {N : ℕ} (x : Tuple N) (hx0 : ∀ i, 0 < x.x i) :
    reciprocalTuple (reciprocalTuple x hx0) (reciprocalReverse_pos x.x hx0) = x := by
  apply Tuple.ext
  exact reciprocalReverse_involutive x.x

theorem reciprocalReverse_image_positiveUpperGap {N : ℕ} (x : Tuple N)
    (hx0 : ∀ i, 0 < x.x i) :
    reciprocalReverse '' PositiveUpperGapCoordinates x =
      PositiveUpperGapCoordinates (reciprocalTuple x hx0) := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact reciprocalReverse_mem_positiveUpperGap x hx0 z hz
  · intro hy
    refine ⟨reciprocalReverse y, ?_, reciprocalReverse_involutive y⟩
    have he := reciprocalReverse_mem_positiveUpperGap (reciprocalTuple x hx0)
      (reciprocalReverse_pos x.x hx0) y hy
    rwa [reciprocalTuple_involutive] at he

/-- Derivative matrix, with reversal as a row permutation of a diagonal matrix. -/
noncomputable def reciprocalReverseDerivative {N : ℕ} (y : Fin N → ℝ) :
    (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  (Matrix.toLin' ((Matrix.diagonal (fun j => -((y j) ^ 2)⁻¹)).submatrix
    Fin.revPerm (Equiv.refl _))).toContinuousLinearMap

theorem hasFDerivAt_reciprocalReverse {N : ℕ} (y : Fin N → ℝ)
    (hy : ∀ j, y j ≠ 0) :
    HasFDerivAt reciprocalReverse (reciprocalReverseDerivative y) y := by
  let dg : Fin N → (Fin N → ℝ) →L[ℝ] ℝ :=
    fun i => -((y i.rev) ^ 2)⁻¹ • ContinuousLinearMap.proj (R := ℝ) i.rev
  have hd : HasFDerivAt reciprocalReverse (ContinuousLinearMap.pi dg) y := by
    apply hasFDerivAt_pi.mpr
    intro i
    have he := (hasDerivAt_inv (𝕜 := ℝ) (hy i.rev)).comp_hasFDerivAt y
      (hasFDerivAt_apply (𝕜 := ℝ) i.rev y)
    simpa only [Function.comp_def, dg, reciprocalReverse] using he
  apply hd.congr_fderiv
  apply ContinuousLinearMap.coe_injective
  apply LinearMap.toMatrix'.injective
  ext i j
  rw [LinearMap.toMatrix'_apply]
  simp [reciprocalReverseDerivative, dg, Matrix.toLin'_apply,
    Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.diagonal_apply, eq_comm]

theorem abs_det_reciprocalReverseDerivative {N : ℕ} (y : Fin N → ℝ) :
    |(reciprocalReverseDerivative y).det| = ∏ j, ((y j) ^ 2)⁻¹ := by
  unfold reciprocalReverseDerivative
  rw [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin',
    Matrix.abs_det_submatrix_equiv_equiv, Matrix.det_diagonal, Finset.abs_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]

/-- Reciprocal reversal, with its exact absolute Jacobian, for arbitrary
nonnegative test functions on the positive interlacing domain. -/
theorem lintegral_reciprocalReverse {N : ℕ} (x : Tuple N)
    (hx0 : ∀ i, 0 < x.x i) (g : (Fin (N + 1) → ℝ) → ℝ≥0∞) :
    ∫⁻ u in PositiveUpperGapCoordinates (reciprocalTuple x hx0), g u =
      ∫⁻ y in PositiveUpperGapCoordinates x,
        ENNReal.ofReal (∏ j, ((y j) ^ 2)⁻¹) * g (reciprocalReverse y) := by
  have he := lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ := (volume : Measure (Fin (N + 1) → ℝ)))
    (isOpen_positiveUpperGapCoordinates x).measurableSet
    (fun y hy => (hasFDerivAt_reciprocalReverse y (fun j => (hy.2 j).ne')).hasFDerivWithinAt)
    (reciprocalReverse_injective (N + 1)).injOn g
  rw [reciprocalReverse_image_positiveUpperGap x hx0] at he
  simpa only [abs_det_reciprocalReverseDerivative] using he

end OV.Orbital
