module

public import HuaPickrell.Lamperti
import Mathlib.Tactic

/-! Pairwise cancellations for the reciprocal drift in Lamperti coordinates. -/

public section

open scoped BigOperators

namespace HuaPickrell

variable {n : ℕ}

private theorem reciprocalDrift_eq_sum (i : Fin n) (x : Fin n → ℝ) :
    reciprocalDrift i x = ∑ j, 2 / (x i - x j) := by
  simp [reciprocalDrift]

private theorem gap_mul_gap_pos (x y : Chamber n) (hx : Strict x) (hy : Strict y)
    {i j : Fin n} (hij : i ≠ j) :
    0 < (x.val i - x.val j) * (y.val i - y.val j) := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hx h)) (sub_neg.mpr (hy h))
  · exact mul_pos (sub_pos.mpr (hx h)) (sub_pos.mpr (hy h))

/-- The singular part is dissipative for two solutions driven by the same noise. -/
theorem reciprocalDrift_dissipative (x y : Chamber n) (hx : Strict x) (hy : Strict y) :
    (∑ i, (x.val i - y.val i) * (reciprocalDrift i x.val - reciprocalDrift i y.val)) ≤ 0 := by
  let F (i j : Fin n) : ℝ := (x.val i - y.val i) *
    (2 / (x.val i - x.val j) - 2 / (y.val i - y.val j))
  have hF (i j : Fin n) : F i j + F j i ≤ 0 := by
    by_cases h : i = j
    · subst j
      simp [F]
    have hxij : x.val i - x.val j ≠ 0 := sub_ne_zero.mpr (hx.injective.ne h)
    have hyij : y.val i - y.val j ≠ 0 := sub_ne_zero.mpr (hy.injective.ne h)
    have hxji : x.val j - x.val i ≠ 0 := sub_ne_zero.mpr (hx.injective.ne (Ne.symm h))
    have hyji : y.val j - y.val i ≠ 0 := sub_ne_zero.mpr (hy.injective.ne (Ne.symm h))
    have heq : F i j + F j i =
        -(2 * ((x.val i - x.val j) - (y.val i - y.val j)) ^ 2) /
          ((x.val i - x.val j) * (y.val i - y.val j)) := by
      unfold F
      field_simp [hxij, hyij, hxji, hyji]
      ring
    rw [heq]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (gap_mul_gap_pos x y hx hy h).le
  have hs : (∑ i, (x.val i - y.val i) *
      (reciprocalDrift i x.val - reciprocalDrift i y.val)) = ∑ i, ∑ j, F i j := by
    simp only [reciprocalDrift_eq_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, F]
  have hdouble : (∑ i, ∑ j, (F i j + F j i)) = 2 * (∑ i, ∑ j, F i j) := by
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => F j i), two_mul]
  have hnonpos : (∑ i, ∑ j, (F i j + F j i)) ≤ 0 :=
    Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => hF i j
  rw [hs]
  linarith

private theorem two_mul_sum_weighted_reciprocal (w x : Fin n → ℝ) :
    2 * (∑ i, w i * reciprocalDrift i x) =
      ∑ i, ∑ j, (w i - w j) * (2 / (x i - x j)) := by
  have hswap (i j : Fin n) : 2 / (x j - x i) = -(2 / (x i - x j)) := by
    rw [← neg_sub, div_neg]
  have hsum : (∑ i, ∑ j, w j * (2 / (x i - x j))) =
      -(∑ i, ∑ j, w i * (2 / (x i - x j))) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [hswap i j, mul_neg]
  have hweighted : (∑ i, w i * reciprocalDrift i x) =
      ∑ i, ∑ j, w i * (2 / (x i - x j)) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [reciprocalDrift_eq_sum, Finset.mul_sum]
  rw [hweighted]
  simp only [sub_mul, Finset.sum_sub_distrib]
  rw [hsum, sub_neg_eq_add, two_mul]

/-- The radial drift has no reciprocal-gap singularity. -/
theorem sum_mul_reciprocalDrift (x : Chamber n) (hx : Strict x) :
    (∑ i, x.val i * reciprocalDrift i x.val) = (n : ℝ) * ((n : ℝ) - 1) := by
  have h := two_mul_sum_weighted_reciprocal x.val x.val
  have hterm (i j : Fin n) :
      (x.val i - x.val j) * (2 / (x.val i - x.val j)) = if j = i then 0 else 2 := by
    split_ifs with hij
    · subst j
      simp
    · exact mul_div_cancel₀ 2 (sub_ne_zero.mpr (hx.injective.ne (Ne.symm hij)))
  simp_rw [hterm] at h
  have hrow (i : Fin n) : (∑ j : Fin n, if j = i then (0 : ℝ) else 2) = (n : ℝ) * 2 - 2 := by
    rw [show (fun j : Fin n => if j = i then (0 : ℝ) else 2) =
        fun j => 2 - if j = i then 2 else 0 by
      funext j
      split_ifs <;> norm_num]
    simp [Finset.sum_sub_distrib]
  simp_rw [hrow] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith [show (n : ℝ) * ((n : ℝ) * 2 - 2) = 2 * ((n : ℝ) * ((n : ℝ) - 1)) by ring]

/-- The index-weighted reciprocal drift bounds the absolute inverse gaps.
This is the pathwise integrability estimate used when strict starts approach a collision. -/
theorem sum_invAbsGap_le_weighted_reciprocal (x : Chamber n) (hx : Strict x) :
    (∑ i : Fin n, ∑ j : Fin n, 1 / |x.val i - x.val j|) ≤
      ∑ i : Fin n, (i.val : ℝ) * reciprocalDrift i x.val := by
  have h := two_mul_sum_weighted_reciprocal (fun i => (i.val : ℝ)) x.val
  have hp (i j : Fin n) : 2 * (1 / |x.val i - x.val j|) ≤
      ((i.val : ℝ) - (j.val : ℝ)) * (2 / (x.val i - x.val j)) := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hx' : 0 < x.val j - x.val i := sub_pos.mpr (hx hij)
      have hi' : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt hij)
      rw [abs_of_neg (sub_neg.mpr (hx hij)), neg_sub]
      have he : ((i.val : ℝ) - (j.val : ℝ)) * (2 / (x.val i - x.val j)) =
          2 * ((j.val : ℝ) - (i.val : ℝ)) / (x.val j - x.val i) := by
        rw [← neg_sub (x.val j) (x.val i), div_neg]
        ring
      rw [he, mul_one_div]
      exact div_le_div_of_nonneg_right (by linarith) hx'.le
    · simp
    · have hx' : 0 < x.val i - x.val j := sub_pos.mpr (hx hji)
      have hi' : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt hji)
      rw [abs_of_pos hx']
      rw [mul_one_div]
      exact le_mul_of_one_le_left (div_nonneg (by norm_num) hx'.le) (by linarith)
  apply (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)).mp
  rw [h]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hp i j

/-- The regular drift paired with the reciprocal drift stays bounded at collisions. -/
theorem exists_lampertiRemainder_reciprocal_bound (s : ℂ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Fin n → ℝ,
      |∑ i, lampertiRemainder s n i y * reciprocalDrift i y| ≤ C := by
  classical
  choose L hL using exists_lampertiRemainder_gap_bound s n
  let C : ℝ := ∑ i : Fin n, ∑ _j : Fin n, (L i : ℝ)
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun _ _ => (L i).coe_nonneg
  refine ⟨C, hC, fun y => ?_⟩
  let w := fun i => lampertiRemainder s n i y
  let f (i j : Fin n) := (w i - w j) * (2 / (y i - y j))
  have hf (i j : Fin n) : |f i j| ≤ 2 * (L i : ℝ) := by
    by_cases h : y i = y j
    · simp only [f, h, sub_self, div_zero, mul_zero, abs_zero]
      positivity
    · have hp : 0 < |y i - y j| := abs_pos.mpr (sub_ne_zero.mpr h)
      have h := hL i j y
      have h' : |w i - w j| / |y i - y j| ≤ (L i : ℝ) := (div_le_iff₀ hp).mpr h
      unfold f
      rw [abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc
        _ = 2 * (|w i - w j| / |y i - y j|) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h' (by norm_num)
  have hsum : |∑ i, ∑ j, f i j| ≤ 2 * C := by
    calc
      _ ≤ ∑ i, |∑ j, f i j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |f i j| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, 2 * (L i : ℝ) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hf i j
      _ = _ := by simp only [C, Finset.mul_sum]
  have he : 2 * (∑ i, w i * reciprocalDrift i y) = ∑ i, ∑ j, f i j :=
    two_mul_sum_weighted_reciprocal w y
  rw [← he, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hsum
  change |∑ i, w i * reciprocalDrift i y| ≤ C
  linarith only [hsum]

end HuaPickrell
