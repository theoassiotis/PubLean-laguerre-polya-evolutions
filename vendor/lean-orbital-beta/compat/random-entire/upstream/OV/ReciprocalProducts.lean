module

public import OV.ReciprocalInterlacing
public import OV.VandermondeBound

/-! # Vandermonde and cross-distance powers under reciprocal reversal -/

@[expose] public section

open Finset Matrix

namespace OV.Orbital

theorem reciprocalReverse_prod {M : Type*} [CommMonoid M] {N : ℕ}
    (x : Fin N → ℝ) (f : ℝ → M) :
    (∏ i, f (reciprocalReverse x i)) = ∏ i, f ((x i)⁻¹) :=
  Equiv.prod_comp Fin.revPerm (fun i => f ((x i)⁻¹))

theorem reciprocalReverse_sum {N : ℕ} (x : Fin N → ℝ) :
    (∑ i, reciprocalReverse x i) = ∑ i, (x i)⁻¹ :=
  Equiv.sum_comp Fin.revPerm (fun i => (x i)⁻¹)

theorem abs_inv_sub_inv_of_pos (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    |a⁻¹ - b⁻¹| = |a - b| / (a * b) := by
  have he : a⁻¹ - b⁻¹ = -(a - b) / (a * b) := by
    field_simp
    ring
  rw [he, abs_div, abs_neg, abs_of_pos (mul_pos ha hb)]

theorem inv_sub_rpow_of_pos (a b t : ℝ) (ha : 0 < a) (hb : 0 < b) :
    |a⁻¹ - b⁻¹| ^ t = |a - b| ^ t * a ^ (-t) * b ^ (-t) := by
  rw [abs_inv_sub_inv_of_pos a b ha hb,
    Real.div_rpow (abs_nonneg _) (mul_nonneg ha.le hb.le),
    Real.mul_rpow ha.le hb.le, Real.rpow_neg ha.le, Real.rpow_neg hb.le]
  simp only [div_eq_mul_inv, _root_.mul_inv_rev]
  ring

theorem abs_det_vandermonde_reciprocalReverse {N : ℕ} (x : Fin N → ℝ)
    (hx0 : ∀ i, 0 < x i) :
    |(Matrix.vandermonde (reciprocalReverse x)).det| =
      |(Matrix.vandermonde x).det| / (∏ i, x i ^ (N - 1)) := by
  have hm : Matrix.vandermonde (reciprocalReverse x) =
      (Matrix.vandermonde (fun i => (x i)⁻¹)).submatrix Fin.revPerm (Equiv.refl _) := by
    ext i j
    rfl
  rw [hm, Matrix.abs_det_submatrix_equiv_equiv, abs_det_vandermonde]
  simp_rw [abs_inv_sub_inv_of_pos _ _ (hx0 _) (hx0 _)]
  rw [Finset.prod_div_distrib, OV.Ensembles.prod_indexPairs_endpoints, ← abs_det_vandermonde]

theorem reciprocalReverse_cross_rpow {N M : ℕ} (x : Fin N → ℝ) (y : Fin M → ℝ)
    (hx0 : ∀ i, 0 < x i) (hy0 : ∀ j, 0 < y j) (a : ℝ) :
    (∏ i, ∏ j, |reciprocalReverse x i - reciprocalReverse y j| ^ a) =
      (∏ i, ∏ j, |x i - y j| ^ a) *
        (∏ i, (x i) ^ (-(M : ℝ) * a)) * (∏ j, (y j) ^ (-(N : ℝ) * a)) := by
  have hr : (∏ i, ∏ j, |reciprocalReverse x i - reciprocalReverse y j| ^ a) =
      ∏ i, ∏ j, |(x i)⁻¹ - (y j)⁻¹| ^ a := by
    rw [reciprocalReverse_prod x (fun t => ∏ j, |t - reciprocalReverse y j| ^ a)]
    apply Finset.prod_congr rfl
    intro i _
    exact reciprocalReverse_prod y (fun t => |(x i)⁻¹ - t| ^ a)
  rw [hr]
  simp_rw [inv_sub_rpow_of_pos _ _ a (hx0 _) (hy0 _),
    Finset.prod_mul_distrib, Finset.prod_const, card_univ, Fintype.card_fin]
  have hp (z : ℝ) (hz : 0 < z) (n : ℕ) : (z ^ (-a)) ^ n = z ^ (-(n : ℝ) * a) := by
    rw [← Real.rpow_mul_natCast hz.le]
    congr 1
    ring
  simp_rw [hp _ (hx0 _) M]
  rw [← Finset.prod_pow]
  simp_rw [hp _ (hy0 _) N]

theorem vandermondePower_eq_abs_det_rpow {N : ℕ} (β : ℝ) (y : Fin N → ℝ) :
    OV.Ensembles.vandermondePower β y = |(Matrix.vandermonde y).det| ^ β := by
  rw [abs_det_vandermonde, rpow_finset_prod _ _ (fun _ _ => abs_nonneg _) β]
  rfl

end OV.Orbital
