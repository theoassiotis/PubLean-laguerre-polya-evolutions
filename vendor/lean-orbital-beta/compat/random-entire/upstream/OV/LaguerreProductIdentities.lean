module

public import OV.LaguerreChangeVariables
public import OV.MixedGammaIntegral

/-! # Product and cross-distance identities in the Laguerre substitution -/

@[expose] public section

open Polynomial Finset Matrix

namespace OV.Orbital

theorem rpow_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (a : ℝ) : (∏ i ∈ s, f i) ^ a = ∏ i ∈ s, (f i) ^ a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      Real.mul_rpow (hf i (Finset.mem_insert_self i s))
        (Finset.prod_nonneg (fun j hj => hf j (Finset.mem_insert_of_mem hj))), ih]
    exact fun j hj => hf j (Finset.mem_insert_of_mem hj)

theorem laguerre_product_rpow {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x)
    (hx0 : ∀ i, 0 < x.x i) (y : Fin (N + 1) → ℝ) (hy : y ∈ PositiveUpperGapCoordinates x) (a : ℝ) :
    (∏ j, (y j) ^ a) = (∏ i, (x.x i) ^ a) * (laguerreRootMap x y (Fin.last N)) ^ a := by
  rw [← rpow_finset_prod univ y (fun j _ => (hy.2 j).le) a,
    laguerreRootMap_product x hx hx0 y hy.1,
    Real.mul_rpow (Finset.prod_nonneg (fun i _ => (hx0 i).le))
      (laguerreRootMap_positive x hx hx0 y hy (Fin.last N)).le,
    rpow_finset_prod univ x.x (fun i _ => (hx0 i).le)]

theorem reverse_cross_product {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x)
    (y : Fin (N + 1) → ℝ) (hy : y ∈ UpperGapCoordinates x) (i : Fin N) :
    (∏ j, |x.x i - y j|) = reverseRootMap x y i.castSucc *
      |∏ k ∈ univ.erase i, (x.x i - x.x k)| := by
  let z := upperGapTuple x y hy
  have hr : reverseRootMap x y i.castSucc = reverseResidues x z i := by
    have he := reverseRootMap_of_tuple x z
    change reverseRootMap x y = _ at he
    rw [he]
    simp
  have hp := reverseRootMap_positive_residues x hx y hy i
  have he : reverseRootMap x y i.castSucc = (∏ j, |x.x i - y j|) /
      |∏ k ∈ univ.erase i, (x.x i - x.x k)| := by
    rw [← abs_of_pos hp, hr]
    simp [reverseResidues, rootPolynomial, Polynomial.eval_prod, abs_div, Finset.abs_prod, z, upperGapTuple]
  have hn := abs_ne_zero.mpr (coordinate_delete_product_ne_zero x hx.injective i)
  exact ((eq_div_iff hn).mp he).symm

theorem laguerre_cross_rpow {N : ℕ} (x : Tuple N) (hx : StrictAnti x.x)
    (hx0 : ∀ i, 0 < x.x i) (y : Fin (N + 1) → ℝ) (hy : y ∈ PositiveUpperGapCoordinates x) (a : ℝ) :
    (∏ i, ∏ j, |x.x i - y j| ^ a) =
      (∏ i, (x.x i) ^ a) * (∏ i : Fin N, (laguerreRootMap x y i.castSucc) ^ a) *
        |(Matrix.vandermonde x.x).det| ^ (2 * a) := by
  have hr (i : Fin N) : reverseRootMap x y i.castSucc = x.x i * laguerreRootMap x y i.castSucc := by
    simp only [laguerreRootMap, Fin.snoc_castSucc]
    exact (mul_div_cancel₀ _ (hx0 i).ne').symm
  have hd : (∏ i, |∏ k ∈ univ.erase i, (x.x i - x.x k)|) = |(Matrix.vandermonde x.x).det| ^ 2 := by
    simp_rw [Finset.abs_prod]
    exact prod_offDiagonal_abs x.x
  simp_rw [← rpow_finset_prod univ (fun j : Fin (N + 1) => |x.x _ - y j|)
    (fun _ _ => abs_nonneg _) a, reverse_cross_product x hx y hy.1,
    Real.mul_rpow (reverseRootMap_positive_residues x hx y hy.1 _).le (abs_nonneg _), hr,
    Real.mul_rpow (hx0 _).le (laguerreRootMap_positive x hx hx0 y hy _).le]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    ← rpow_finset_prod univ (fun i => |∏ k ∈ univ.erase i, (x.x i - x.x k)|)
      (fun _ _ => abs_nonneg _) a, hd, ← Real.rpow_natCast_mul (abs_nonneg _) 2 a]
  norm_num only [Nat.cast_ofNat]

end OV.Orbital
