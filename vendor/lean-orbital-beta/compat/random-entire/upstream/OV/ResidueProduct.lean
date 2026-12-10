module

public import OV.GammaRootFactorization

/-! # Rewriting the residue density in the standard Dixon–Anderson form -/

@[expose] public section

open Matrix Polynomial Finset

namespace OV.Orbital

private theorem real_rpow_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (a : ℝ) : (∏ i ∈ s, f i) ^ a = ∏ i ∈ s, (f i) ^ a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      Real.mul_rpow (hf i (Finset.mem_insert_self i s))
        (Finset.prod_nonneg (fun j hj => hf j (Finset.mem_insert_of_mem hj))), ih]
    exact fun j hj => hf j (Finset.mem_insert_of_mem hj)

theorem residueWeights_eq_abs_products {N : ℕ} (y : Tuple (N + 1)) (hy : StrictAnti y.x)
    (x : Tuple N) (hx : StrictInterlaces x y) (j : Fin (N + 1)) :
    residueWeights y x j = (∏ i, |y.x j - x.x i|) / |topDeleteProduct y.x j| := by
  calc
    _ = |residueWeights y x j| := (abs_of_pos (residueWeights_pos hy hx j)).symm
    _ = _ := by
      simp [residueWeights, rootPolynomial, Polynomial.eval_prod, abs_div,
        Finset.abs_prod, topDeleteProduct]

theorem prod_residueWeights_rpow {N : ℕ} (y : Tuple (N + 1)) (hy : StrictAnti y.x)
    (x : Tuple N) (hx : StrictInterlaces x y) (a : ℝ) :
    (∏ j, (residueWeights y x j) ^ a) =
      (∏ i, ∏ j, |x.x i - y.x j| ^ a) / |(Matrix.vandermonde y.x).det| ^ (2 * a) := by
  have hden : (∏ j, |topDeleteProduct y.x j|) = |(Matrix.vandermonde y.x).det| ^ 2 := by
    rw [← Finset.abs_prod, abs_prod_topDeleteProduct]
  simp_rw [residueWeights_eq_abs_products y hy x hx]
  simp_rw [Real.div_rpow (Finset.prod_nonneg (fun i _ => abs_nonneg _)) (abs_nonneg _),
    real_rpow_prod univ (fun i : Fin N => |y.x _ - x.x i|) (fun _ _ => abs_nonneg _) a]
  rw [Finset.prod_div_distrib, ← real_rpow_prod univ (fun j => |topDeleteProduct y.x j|)
    (fun _ _ => abs_nonneg _) a, hden, ← Real.rpow_natCast_mul (abs_nonneg _) 2 a]
  congr 1
  rw [Finset.prod_comm]
  simp_rw [abs_sub_comm]

noncomputable def dixonAndersonDensityReal {N : ℕ} (θ : ℝ) (y : Fin (N + 1) → ℝ)
    (x : Fin N → ℝ) : ℝ :=
  Real.Gamma ((N + 1 : ℝ) * θ) / Real.Gamma θ ^ (N + 1) *
    |(Matrix.vandermonde y).det| ^ (1 - 2 * θ) * |(Matrix.vandermonde x).det| *
      (∏ i, ∏ j, |x i - y j| ^ (θ - 1))

/-- This is exactly the Vandermonde / cross-distance expression in AN
Proposition 1.2, with the Gamma normalization and theta=beta/2 convention. -/
theorem residueDensityReal_eq_standard {N : ℕ} (θ : ℝ) (y : Tuple (N + 1))
    (hy : StrictAnti y.x) (x : Tuple N) (hx : StrictInterlaces x y) :
    residueDensityReal θ y.x x.x = dixonAndersonDensityReal θ y.x x.x := by
  have hv : 0 < |(Matrix.vandermonde y.x).det| :=
    abs_pos.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hy.injective)
  have he : |(Matrix.vandermonde y.x).det| ^ (1 - 2 * θ) =
      (|(Matrix.vandermonde y.x).det| * |(Matrix.vandermonde y.x).det| ^ (2 * (θ - 1)))⁻¹ := by
    calc
      _ = |(Matrix.vandermonde y.x).det| ^ (-(1 + 2 * (θ - 1))) := by congr 1; ring
      _ = (|(Matrix.vandermonde y.x).det| ^ (1 + 2 * (θ - 1)))⁻¹ := Real.rpow_neg hv.le _
      _ = _ := by rw [Real.rpow_add hv, Real.rpow_one]
  have hr : (∏ j, ((∏ i, (y.x j - x.x i)) / topDeleteProduct y.x j) ^ (θ - 1)) =
      ∏ j, (residueWeights y x j) ^ (θ - 1) := by
    simp [residueWeights, rootPolynomial, topDeleteProduct, Polynomial.eval_prod]
  rw [residueDensityReal, hr, prod_residueWeights_rpow y hy x hx,
    dixonAndersonDensityReal, he]
  simp only [div_eq_mul_inv, _root_.mul_inv_rev]
  ring

end OV.Orbital
