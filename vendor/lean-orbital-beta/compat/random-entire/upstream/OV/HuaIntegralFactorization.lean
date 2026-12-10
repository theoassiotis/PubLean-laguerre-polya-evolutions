module

public import OV.HuaProductIdentities

/-! # Real factorization of the complex-parameter Hua interlacing integral

The imaginary parameter enters through an unwrapped principal arctangent.
No complex Gamma integral or extra restriction on that parameter is required.
-/

@[expose] public section

open Matrix Finset

namespace OV.Orbital

theorem huaRootMap_cross_rpow {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x)
    (y : Fin (N + 1) → ℝ) (hy : y ∈ UpperGapCoordinates x) (a : ℝ) :
    (∏ i, ∏ j, |x.x i - y j| ^ a) =
      (∏ i, (1 + (x.x i)^2) ^ a) * (∏ i : Fin N, (huaRootMap x y i.castSucc) ^ a) *
        |(Matrix.vandermonde x.x).det| ^ (2 * a) := by
  have hr (i : Fin N) : reverseRootMap x y i.castSucc = (1 + (x.x i)^2) * huaRootMap x y i.castSucc := by
    simp only [huaRootMap, Fin.snoc_castSucc]
    exact (mul_div_cancel₀ _ (by positivity : (1 + (x.x i)^2) ≠ 0)).symm
  have hd : (∏ i, |∏ k ∈ univ.erase i, (x.x i - x.x k)|) = |(Matrix.vandermonde x.x).det| ^ 2 := by
    simp_rw [Finset.abs_prod]
    exact prod_offDiagonal_abs x.x
  simp_rw [← rpow_finset_prod univ (fun j : Fin (N + 1) => |x.x _ - y j|)
    (fun _ _ => abs_nonneg _) a, reverse_cross_product x hx y hy,
    Real.mul_rpow (reverseRootMap_positive_residues x hx y hy _).le (abs_nonneg _), hr,
    Real.mul_rpow (by positivity : (0 : ℝ) ≤ 1 + (x.x _)^2) (huaRootMap_pos x hx y hy _).le]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    ← rpow_finset_prod univ (fun i => |∏ k ∈ univ.erase i, (x.x i - x.x k)|)
      (fun _ _ => abs_nonneg _) a, hd, ← Real.rpow_natCast_mul (abs_nonneg _) 2 a]
  norm_num only [Nat.cast_ofNat]

noncomputable def huaInterlacingWeight {N : ℕ} (p b θ : ℝ) (x : Tuple N)
    (y : Fin (N + 1) → ℝ) : ℝ :=
  |(Matrix.vandermonde y).det| * (∏ j, (1 + (y j)^2) ^ (-p)) *
    (∏ i, ∏ j, |x.x i - y j| ^ (θ - 1)) * Real.exp (2 * b * ∑ j, Real.arctan (y j))

noncomputable def huaRootWeight {N : ℕ} (p b θ : ℝ) (r : Fin (N + 1) → ℝ) : ℝ :=
  ((huaScale r)^2 + (huaTrace r)^2) ^ (-p) *
    (∏ i : Fin N, (r i.castSucc) ^ (θ - 1)) *
      Real.exp (2 * b * Real.arctan (huaTrace r / huaScale r))

noncomputable def huaLowerFactor {N : ℕ} (p b θ : ℝ) (x : Tuple N) : ℝ :=
  |(Matrix.vandermonde x.x).det| ^ (2 * θ - 1) *
    (∏ i, (1 + (x.x i)^2) ^ (-p + θ)) * Real.exp (2 * b * ∑ i, Real.arctan (x.x i))

theorem huaLowerFactor_pos {N : ℕ} (p b θ : ℝ) (x : Tuple N) (hx : StrictAnti x.x) :
    0 < huaLowerFactor p b θ x := by
  unfold huaLowerFactor
  exact mul_pos (mul_pos
    (Real.rpow_pos_of_pos (abs_pos.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hx.injective)) _)
    (Finset.prod_pos (fun _ _ => Real.rpow_pos_of_pos (by positivity) _))) (Real.exp_pos _)

theorem huaInterlacingWeight_factorization {N : ℕ} (p b θ : ℝ) (x : Tuple N)
    (hx : StrictAnti x.x) (y : Fin (N + 1) → ℝ) (hy : y ∈ UpperGapCoordinates x) :
    huaInterlacingWeight p b θ x y = huaLowerFactor p b θ x *
      (|(Matrix.vandermonde y).det| / (|(Matrix.vandermonde x.x).det| * ∏ i, (1 + (x.x i)^2))) *
        huaRootWeight p b θ (huaRootMap x y) := by
  have hD : 0 < |(Matrix.vandermonde x.x).det| :=
    abs_pos.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hx.injective)
  have hP : 0 < ∏ i, (1 + (x.x i)^2) := Finset.prod_pos (fun _ _ => by positivity)
  have hA := huaScale_pos _ (huaRootMap_pos x hx y hy)
  have hB : 0 < (huaScale (huaRootMap x y))^2 + (huaTrace (huaRootMap x y))^2 := by positivity
  have hpow : (∏ j, (1 + (y j)^2) ^ (-p)) =
      (∏ i, (1 + (x.x i)^2) ^ (-p)) *
        ((huaScale (huaRootMap x y))^2 + (huaTrace (huaRootMap x y))^2) ^ (-p) := by
    rw [← rpow_finset_prod univ (fun j => 1 + (y j)^2) (fun _ _ => by positivity) (-p),
      huaRootMap_modulus_product x hx y hy, Real.mul_rpow hP.le hB.le,
      rpow_finset_prod univ (fun i => 1 + (x.x i)^2) (fun _ _ => by positivity)]
  have hexp : Real.exp (2 * b * ∑ j, Real.arctan (y j)) =
      Real.exp (2 * b * ∑ i, Real.arctan (x.x i)) *
        Real.exp (2 * b * Real.arctan (huaTrace (huaRootMap x y) / huaScale (huaRootMap x y))) := by
    rw [huaRootMap_arctan_sum x hx y hy, mul_add, Real.exp_add]
  have hDP : |(Matrix.vandermonde x.x).det| ^ (2 * θ - 1) =
      |(Matrix.vandermonde x.x).det| * |(Matrix.vandermonde x.x).det| ^ (2 * (θ - 1)) := by
    have he : 2 * θ - 1 = 1 + 2 * (θ - 1) := by ring
    rw [he, Real.rpow_add hD, Real.rpow_one]
  have hPP : (∏ i, (1 + (x.x i)^2) ^ (-p + θ)) =
      (∏ i, (1 + (x.x i)^2)) * (∏ i, (1 + (x.x i)^2) ^ (-p)) *
        (∏ i, (1 + (x.x i)^2) ^ (θ - 1)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have he : -p + θ = (1 + (-p)) + (θ - 1) := by ring
    rw [he, Real.rpow_add (by positivity), Real.rpow_add (by positivity), Real.rpow_one]
  rw [huaInterlacingWeight, hpow, huaRootMap_cross_rpow x hx y hy, hexp,
    huaLowerFactor, huaRootWeight, hDP, hPP]
  field_simp [hD.ne', hP.ne']

end OV.Orbital
