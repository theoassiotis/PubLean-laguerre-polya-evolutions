module

public import InterlacingDiffusions.Analysis.KarlinMcGregor
public import InterlacingDiffusions.Analysis.ExponentialDeterminant

/-! Positivity of the determinant of Mathlib's actual real Gaussian density.
The nonnegative parameter is the variance. No stochastic identification is asserted. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace InterlacingDiffusions

/-- Separate the Gaussian density into a positive row factor, column factor,
and the exponential kernel. This identity also holds at zero variance. -/
theorem gaussianPDFReal_exp_factorization (a b : ℝ) (v : ℝ≥0) :
    gaussianPDFReal a v b = gaussianPDFReal a v 0 *
      Real.exp (-b ^ 2 / (2 * (v : ℝ))) * Real.exp ((a / (v : ℝ)) * b) := by
  unfold gaussianPDFReal
  simp only [mul_assoc, ← Real.exp_add]
  congr 2
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- Exact factorization of the actual Gaussian determinant. -/
theorem gaussian_determinant_factorization {n : ℕ} (x y : Fin n → ℝ) (v : ℝ≥0) :
    determinantKernel (fun a b => gaussianPDFReal a v b) x y =
      (∏ i, gaussianPDFReal (x i) v 0) *
      (∏ j, Real.exp (-(y j) ^ 2 / (2 * (v : ℝ)))) *
      exponentialDet (fun i => x i / (v : ℝ)) y := by
  have hmatrix : Matrix.of (fun i j => gaussianPDFReal (x i) v (y j)) =
      Matrix.of (fun i j => gaussianPDFReal (x i) v 0 *
        (Real.exp (-(y j) ^ 2 / (2 * (v : ℝ))) *
          Real.exp ((x i / (v : ℝ)) * y j))) := by
    ext i j
    simp only [Matrix.of_apply]
    rw [gaussianPDFReal_exp_factorization]
    exact mul_assoc _ _ _
  unfold determinantKernel
  rw [hmatrix, Matrix.det_mul_column]
  have hcol := Matrix.det_mul_row
    (fun j => Real.exp (-(y j) ^ 2 / (2 * (v : ℝ))))
    (Matrix.of (fun i j => Real.exp ((x i / (v : ℝ)) * y j)))
  simp only [Matrix.of_apply] at hcol
  calc
    _ = (∏ i, gaussianPDFReal (x i) v 0) *
        ((∏ j, Real.exp (-(y j) ^ 2 / (2 * (v : ℝ)))) *
          exponentialDet (fun i => x i / (v : ℝ)) y) :=
      congrArg (fun r => (∏ i, gaussianPDFReal (x i) v 0) * r) hcol
    _ = _ := (mul_assoc _ _ _).symm

/-- Strictly ordered arguments give a strictly positive Gaussian determinant
for every nonzero variance. -/
theorem gaussian_determinant_pos {n : ℕ} (x y : Fin n → ℝ) {v : ℝ≥0}
    (hv : v ≠ 0) (hx : StrictMono x) (hy : StrictMono y) :
    0 < determinantKernel (fun a b => gaussianPDFReal a v b) x y := by
  rw [gaussian_determinant_factorization]
  apply mul_pos
  · apply mul_pos
    · exact Finset.prod_pos fun i _ => gaussianPDFReal_pos _ _ _ hv
    · exact Finset.prod_pos fun j _ => Real.exp_pos _
  · exact exponentialDet_pos _ _
      (hx.div_const (show 0 < (v : ℝ) by exact_mod_cast (pos_iff_ne_zero.mpr hv))) hy

/-- Weakly ordered arguments give a nonnegative Gaussian determinant.
This statement includes zero variance. -/
theorem gaussian_determinant_nonneg {n : ℕ} (x y : Fin n → ℝ) (v : ℝ≥0)
    (hx : Monotone x) (hy : Monotone y) :
    0 ≤ determinantKernel (fun a b => gaussianPDFReal a v b) x y := by
  rw [gaussian_determinant_factorization]
  exact mul_nonneg (mul_nonneg
    (Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _)
    (Finset.prod_nonneg fun j _ => (Real.exp_pos _).le))
    (exponentialDet_nonneg _ _ (hx.div_const v.coe_nonneg) hy)

/-- Joint continuity in both configurations at any fixed variance. -/
theorem continuous_gaussian_determinant (n : ℕ) (v : ℝ≥0) :
    Continuous (Function.uncurry
      (fun x y : Fin n → ℝ => determinantKernel (fun a b => gaussianPDFReal a v b) x y)) := by
  unfold determinantKernel gaussianPDFReal
  apply Continuous.matrix_det
  refine continuous_pi fun i => continuous_pi fun j => ?_
  change Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
    (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
      Real.exp (-(p.2 j - p.1 i) ^ 2 / (2 * (v : ℝ))))
  fun_prop

theorem measurable_gaussian_determinant (n : ℕ) (v : ℝ≥0) :
    Measurable (Function.uncurry
      (fun x y : Fin n → ℝ => determinantKernel (fun a b => gaussianPDFReal a v b) x y)) :=
  (continuous_gaussian_determinant n v).measurable

end InterlacingDiffusions
