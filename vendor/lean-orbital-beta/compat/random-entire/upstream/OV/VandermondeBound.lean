module

public import OV.HuaPickrellIntegrability
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.MeasureTheory.Integral.Pi

/-! # Sharp coordinatewise growth bound for the Vandermonde weight -/

@[expose] public section

open Finset

namespace OV.Ensembles

/-- Each coordinate occurs exactly N-1 times among the unordered pairs. -/
theorem prod_indexPairs_endpoints {M : Type*} [CommMonoid M] {N : ℕ} (g : Fin N → M) :
    (∏ p ∈ indexPairs N, (g p.1 * g p.2)) = ∏ i, g i ^ (N - 1) := by
  classical
  have hsplit (i j : Fin N) :
      (if i < j then g i * g j else 1) =
        (if i < j then g i else 1) * (if i < j then g j else 1) := by
    split_ifs <;> simp
  unfold indexPairs
  rw [Finset.prod_filter, Fintype.prod_prod_type]
  simp_rw [hsplit, Finset.prod_mul_distrib]
  conv_lhs => arg 2; rw [Finset.prod_comm]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have hgt : (univ.filter (fun j : Fin N => i < j)) = Ioi i := by ext j; simp
  have hlt : (univ.filter (fun j : Fin N => j < i)) = Iio i := by ext j; simp
  rw [← Finset.prod_filter, ← Finset.prod_filter, hgt, hlt,
    Finset.prod_const, Finset.prod_const, ← pow_add, Fin.card_Ioi, Fin.card_Iio]
  congr 1
  have := i.isLt
  omega

/-- The quadratic identity behind the optimal one-coordinate growth exponent. -/
theorem abs_sub_rpow_le (x y β : ℝ) (hβ : 0 ≤ β) :
    |x - y| ^ β ≤ (1 + x ^ 2) ^ (β / 2) * (1 + y ^ 2) ^ (β / 2) := by
  have hq : |x - y| ^ 2 ≤ (1 + x ^ 2) * (1 + y ^ 2) := by
    rw [sq_abs]
    nlinarith [sq_nonneg (1 + x * y)]
  have h := Real.rpow_le_rpow (sq_nonneg |x - y|) hq
    (div_nonneg hβ (by norm_num : (0 : ℝ) ≤ 2))
  rw [← Real.rpow_natCast_mul (abs_nonneg _) 2,
    Real.mul_rpow (by positivity : 0 ≤ 1 + x ^ 2) (by positivity : 0 ≤ 1 + y ^ 2)] at h
  simpa only [Nat.cast_ofNat, mul_div_cancel₀ β (by norm_num : (2 : ℝ) ≠ 0)] using h

/-- The exact exponent beta*(N-1)/2 permits the full source parameter range,
without a dimension-dependent extra assumption on Re(s). -/
theorem vandermondePower_le {N : ℕ} (β : ℝ) (hβ : 0 ≤ β) (x : Fin N → ℝ) :
    vandermondePower β x ≤ ∏ i, (1 + (x i) ^ 2) ^ (β * ((N : ℝ) - 1) / 2) := by
  calc
    vandermondePower β x ≤
        ∏ p ∈ indexPairs N, ((1 + (x p.1) ^ 2) ^ (β / 2) *
          (1 + (x p.2) ^ 2) ^ (β / 2)) :=
      Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
        (fun p _ => abs_sub_rpow_le _ _ _ hβ)
    _ = ∏ i, ((1 + (x i) ^ 2) ^ (β / 2)) ^ (N - 1) :=
      prod_indexPairs_endpoints (fun i : Fin N => (1 + (x i) ^ 2) ^ (β / 2))
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ 1 + (x i) ^ 2)]
      congr 1
      rw [Nat.cast_sub (by have := i.isLt; omega : 1 ≤ N), Nat.cast_one]
      ring

/-- A second bound, suited to inverse-Laguerre weights near zero and infinity. -/
theorem vandermondePower_le_one_add_abs {N : ℕ} (β : ℝ) (hβ : 0 ≤ β) (x : Fin N → ℝ) :
    vandermondePower β x ≤ ∏ i, (1 + |x i|) ^ (β * ((N : ℝ) - 1)) := by
  have hpair (i j : Fin N) :
      |x i - x j| ^ β ≤ (1 + |x i|) ^ β * (1 + |x j|) ^ β := by
    have hb : |x i - x j| ≤ (1 + |x i|) * (1 + |x j|) := by
      have ht := abs_sub (x i) (x j)
      nlinarith [mul_nonneg (abs_nonneg (x i)) (abs_nonneg (x j))]
    have hr := Real.rpow_le_rpow (abs_nonneg _) hb hβ
    rwa [Real.mul_rpow (by positivity : 0 ≤ 1 + |x i|) (by positivity : 0 ≤ 1 + |x j|)] at hr
  calc
    _ ≤ ∏ p ∈ indexPairs N, ((1 + |x p.1|) ^ β * (1 + |x p.2|) ^ β) :=
      Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) (fun p _ => hpair _ _)
    _ = ∏ i, ((1 + |x i|) ^ β) ^ (N - 1) :=
      prod_indexPairs_endpoints (fun i : Fin N => (1 + |x i|) ^ β)
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ 1 + |x i|)]
      congr 1
      rw [Nat.cast_sub (by have := i.isLt; omega : 1 ≤ N), Nat.cast_one]

/-- Full Hua–Pickrell weight dominated by a product of integrable scalar
weights, with no chamber restriction needed for the bound. -/
theorem hpWeight_le_product {N : ℕ} (β : ℝ) (hβ : 0 ≤ β) (s : ℂ) (x : OV.Tuple N) :
    hpWeight β s x ≤ ∏ i, hpOneBody β s 1 (x.x i) := by
  calc
    _ ≤ (∏ i, hpOneBody β s N (x.x i)) *
        ∏ i, (1 + (x.x i) ^ 2) ^ (β * ((N : ℝ) - 1) / 2) :=
      mul_le_mul_of_nonneg_left (vandermondePower_le β hβ x.x)
        (Finset.prod_nonneg (fun i _ => (hpOneBody_pos β s N _).le))
    _ = _ := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun i _ => hpOneBody_cancel_growth β s N (x.x i))

end OV.Ensembles
