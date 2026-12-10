module

public import OV.AugmentedResidueJacobian

/-! # Exact augmented residue Jacobian determinant -/

@[expose] public section

open Matrix Polynomial Finset

namespace OV.Orbital

noncomputable def topDeleteProduct {N : ℕ} (y : Fin (N + 1) → ℝ) (j : Fin (N + 1)) : ℝ :=
  ∏ k ∈ univ.erase j, (y j - y k)

/-- Columns 0,...,N-1 differentiate the roots; the final column differentiates
the total Gamma mass. The signs and powers are explicit. -/
noncomputable def gammaRootJacobianMatrix {N : ℕ} (y : Fin (N + 1) → ℝ)
    (x : Fin N → ℝ) (t : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of (fun j i => (topDeleteProduct y j)⁻¹ *
    (Fin.lastCases 1 (fun _ => -t) i * augmentedEvaluationMatrix y x j i))

theorem abs_prod_topDeleteProduct {N : ℕ} (y : Fin (N + 1) → ℝ) :
    |∏ j, topDeleteProduct y j| = |(Matrix.vandermonde y).det| ^ 2 := by
  rw [Finset.abs_prod]
  simp only [topDeleteProduct, Finset.abs_prod]
  exact prod_offDiagonal_abs y

/-- The exact determinant needed for the Gamma-to-(roots,total) substitution.
It has no assumptions about the density or the parameter theta. -/
theorem abs_det_gammaRootJacobianMatrix {N : ℕ} (y : Fin (N + 1) → ℝ)
    (hy : Function.Injective y) (x : Fin N → ℝ) (hx : Function.Injective x) (t : ℝ) :
    |(gammaRootJacobianMatrix y x t).det| =
      |t| ^ N * |(Matrix.vandermonde x).det| / |(Matrix.vandermonde y).det| := by
  have hc : (∏ i : Fin (N + 1), Fin.lastCases (1 : ℝ) (fun _ => -t) i) = (-t) ^ N := by
    rw [Fin.prod_univ_castSucc]
    simp
  have hd : (gammaRootJacobianMatrix y x t).det =
      (∏ j, (topDeleteProduct y j)⁻¹) *
        ((-t) ^ N * (augmentedEvaluationMatrix y x).det) := by
    calc
      _ = (∏ j, (topDeleteProduct y j)⁻¹) *
          (Matrix.of (fun (j i : Fin (N + 1)) =>
            Fin.lastCases 1 (fun _ => -t) i * augmentedEvaluationMatrix y x j i)).det :=
        Matrix.det_mul_column _ _
      _ = _ := by rw [Matrix.det_mul_row, hc]
  rw [hd, abs_mul, abs_mul, abs_pow, abs_neg, Finset.prod_inv_distrib,
    abs_inv, abs_prod_topDeleteProduct, abs_det_augmentedEvaluationMatrix y x hx]
  have hn : |(Matrix.vandermonde y).det| ≠ 0 :=
    abs_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hy)
  field_simp

end OV.Orbital
