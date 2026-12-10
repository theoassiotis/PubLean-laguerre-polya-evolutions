module

public import LaguerreEvolution.Internal.JacobiDiffusionRegularity
public import LaguerreGeneral.Internal.FinitePairSums
import Mathlib.Tactic

/-! Exact trace and coordinate comparison for the literal Jacobi drift.
Distinct coordinates are explicit wherever singular interactions cancel. -/

public section

open Set
open scoped BigOperators

namespace LaguerreGeneral.Internal

lemma jacobi_interaction_pair (u v : ℝ) (hne : u ≠ v) :
    2 * u * (1 - u) / (u - v) + 2 * v * (1 - v) / (v - u) = 2 * (1 - u - v) := by
  have h1 := sub_ne_zero.mpr hne
  have h2 := sub_ne_zero.mpr hne.symm
  field_simp
  ring

lemma jacobi_interaction_sum (n : ℕ) (x : Fin n → ℝ) (hx : Function.Injective x) :
    (∑ i, ∑ j ∈ Finset.univ.erase i, 2 * x i * (1 - x i) / (x i - x j)) =
      (n : ℝ) * ((n : ℝ) - 1) - 2 * ((n : ℝ) - 1) * ∑ i, x i := by
  have hpair : (∑ i, ∑ j ∈ Finset.univ.erase i, 2 * x i * (1 - x i) / (x i - x j)) =
      ∑ i, ∑ j ∈ Finset.univ.erase i, (1 - x i - x j) := by
    rw [sum_erase_eq_sum_lt_pair_generic, sum_erase_eq_sum_lt_pair_generic]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j hj
    have hij := (Finset.mem_filter.mp hj).2
    rw [jacobi_interaction_pair _ _ (hx.ne hij.ne)]
    ring
  rw [hpair]
  have hrow (i : Fin n) : (∑ j ∈ Finset.univ.erase i, (1 - x i - x j)) =
      ((n : ℝ) - 1) * (1 - x i) - ((∑ j, x j) - x i) := by
    have hc := Finset.sum_erase_add (s := Finset.univ) (f := fun _ : Fin n => (1 : ℝ)) (by simp : i ∈ Finset.univ)
    have hxsum := Finset.sum_erase_add (s := Finset.univ) (f := x) (by simp : i ∈ Finset.univ)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hc
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ.erase i).card : ℝ) = (n : ℝ) - 1 := by linarith
    rw [hcard]
    linarith
  simp_rw [hrow]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

lemma jacobiItoDrift_sum (n : ℕ) (a b θ : ℝ) (x : Fin n → ℝ) (hx : Function.Injective x) :
    (∑ i, jacobiItoDrift n a b θ x i) =
      2 * θ * ((n : ℝ) * (a + (n : ℝ) - 1) -
        (a + b + 2 * ((n : ℝ) - 1)) * ∑ i, x i) := by
  simp only [jacobiItoDrift, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [jacobi_interaction_sum n x hx]
  ring

lemma div_le_div_same_sign (q r s : ℝ) (hq : 0 ≤ q) (hsr : s ≤ r) (hrs : 0 < r * s) :
    q / r ≤ q / s := by
  have hr : r ≠ 0 := (mul_ne_zero_iff.mp hrs.ne.symm).1
  have hs : s ≠ 0 := (mul_ne_zero_iff.mp hrs.ne.symm).2
  have hid : q / s - q / r = q * (r - s) / (r * s) := by field_simp
  have hn : 0 ≤ q * (r - s) / (r * s) :=
    div_nonneg (mul_nonneg hq (sub_nonneg.mpr hsr)) hrs.le
  linarith

lemma jacobiItoDrift_cooperative (n : ℕ) (a b θ : ℝ) (hθ : 0 ≤ θ)
    (x y : Fin n → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (hxcube : x ∈ Icc (0 : Fin n → ℝ) 1) (hxy : x ≤ y)
    (i : Fin n) (hi : x i = y i) :
    jacobiItoDrift n a b θ x i ≤ jacobiItoDrift n a b θ y i := by
  have hq : 0 ≤ 2 * x i * (1 - x i) := by
    exact mul_nonneg (mul_nonneg (by norm_num) (hxcube.1 i)) (sub_nonneg.mpr (hxcube.2 i))
  have hsum : (∑ j ∈ Finset.univ.erase i, 2 * x i * (1 - x i) / (x i - x j)) ≤
      ∑ j ∈ Finset.univ.erase i, 2 * x i * (1 - x i) / (x i - y j) := by
    apply Finset.sum_le_sum
    intro j hj
    have hji := (Finset.mem_erase.mp hj).1
    have hp : 0 < (x i - x j) * (x i - y j) := by
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · exact mul_pos (sub_pos.mpr (hx hlt)) (sub_pos.mpr (by rw [hi]; exact hy hlt))
      · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hx hgt)) (sub_neg.mpr (by rw [hi]; exact hy hgt))
    exact div_le_div_same_sign _ _ _ hq (sub_le_sub_left (hxy j) _) hp
  unfold jacobiItoDrift
  rw [← hi]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hθ)
  linarith only [hsum]

end LaguerreGeneral.Internal
