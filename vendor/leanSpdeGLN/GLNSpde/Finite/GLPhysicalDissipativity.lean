module

public import GLNSpde.Draft.Statements
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A global one-sided Lipschitz bound for the physical finite GL drift.
Repeated coordinates are allowed precisely when their common value is zero. -/

@[expose] public section
noncomputable section

open scoped BigOperators
namespace GLNSpde
open Draft

/-- The difference of the two interaction terms is controlled by the
product of the coordinate differences. The nonnegative error is an
explicit squared cross product divided by the two gaps. -/
theorem glPhysicalPair_square (x₁ x₂ y₁ y₂ : ℝ)
    (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂) :
    (x₁ - y₁) * (x₂ - y₂) -
        ((x₁ - y₁) - (x₂ - y₂)) * (x₁ * x₂ / (x₁ - x₂) - y₁ * y₂ / (y₁ - y₂)) =
      (x₁ * y₂ - x₂ * y₁) ^ 2 / ((x₁ - x₂) * (y₁ - y₂)) := by
  field_simp [sub_ne_zero.mpr hx, sub_ne_zero.mpr hy]
  ring

private theorem glPhysicalPair_le (x₁ x₂ y₁ y₂ : ℝ)
    (hx : x₂ ≤ x₁) (hy : y₂ ≤ y₁)
    (hxzero : x₁ = x₂ → x₁ = 0) (hyzero : y₁ = y₂ → y₁ = 0) :
    ((x₁ - y₁) - (x₂ - y₂)) * (x₁ * x₂ / (x₁ - x₂) - y₁ * y₂ / (y₁ - y₂)) ≤
      (x₁ - y₁) * (x₂ - y₂) := by
  by_cases hxeq : x₁ = x₂
  · have hx₁ := hxzero hxeq
    have hx₂ : x₂ = 0 := hxeq.symm.trans hx₁
    subst x₁
    subst x₂
    by_cases hyeq : y₁ = y₂
    · have hy₁ := hyzero hyeq
      have hy₂ : y₂ = 0 := hyeq.symm.trans hy₁
      simp [hy₁, hy₂]
    · have h : (-y₁ - -y₂) * -(y₁ * y₂ / (y₁ - y₂)) = y₁ * y₂ := by
        field_simp [sub_ne_zero.mpr hyeq]
        ring
      simpa using h.le
  · by_cases hyeq : y₁ = y₂
    · have hy₁ := hyzero hyeq
      have hy₂ : y₂ = 0 := hyeq.symm.trans hy₁
      subst y₁
      subst y₂
      have h : (x₁ - x₂) * (x₁ * x₂ / (x₁ - x₂)) = x₁ * x₂ := by
        field_simp [sub_ne_zero.mpr hxeq]
      simpa using h.le
    · have hpos : 0 < (x₁ - x₂) * (y₁ - y₂) :=
        mul_pos (sub_pos.mpr (lt_of_le_of_ne hx (Ne.symm hxeq)))
          (sub_pos.mpr (lt_of_le_of_ne hy (Ne.symm hyeq)))
      have hsq := div_nonneg (sq_nonneg (x₁ * y₂ - x₂ * y₁)) hpos.le
      rw [← glPhysicalPair_square x₁ x₂ y₁ y₂ hxeq hyeq] at hsq
      linarith

/-- A quadratic estimate for the physical GL drift at every finite rank.
The assumptions also cover a positive simple prefix with an arbitrary
absorbing zero tail. -/
theorem glFiniteDrift_oneSided (θ : ℝ) {n : ℕ} (x y : Fin n → ℝ)
    (hx : Antitone x) (hy : Antitone y)
    (hxzero : ∀ i j, i ≠ j → x i = x j → x i = 0)
    (hyzero : ∀ i j, i ≠ j → y i = y j → y i = 0) :
    (∑ i, (x i - y i) * (glFiniteDrift θ x i - glFiniteDrift θ y i)) ≤
      ((θ + (n : ℝ)) / 2) * ∑ i, (x i - y i) ^ 2 := by
  let d (i : Fin n) := x i - y i
  let A (i j : Fin n) := x i * x j / (x i - x j) - y i * y j / (y i - y j)
  have hanti (i j : Fin n) : A j i = -A i j := by
    unfold A
    rw [show x j - x i = -(x i - x j) by ring, show y j - y i = -(y i - y j) by ring,
      div_neg, div_neg, mul_comm (x j), mul_comm (y j)]
    ring
  have hfull (z : Fin n → ℝ) (i : Fin n) :
      finiteInteraction 0 z i = ∑ j, z i * z j / (z i - z j) := by
    have h := Finset.sum_erase_add Finset.univ
      (fun j => z i * z j / (z i - z j)) (Finset.mem_univ i)
    simpa only [finiteInteraction, add_zero, sub_self, div_zero, add_zero] using h
  have he (i : Fin n) :
      glFiniteDrift θ x i - glFiniteDrift θ y i = θ / 2 * d i + ∑ j, A i j := by
    simp only [glFiniteDrift, hfull, A, Finset.sum_sub_distrib]
    dsimp only [d]
    ring
  have hswap : (∑ i, ∑ j, d j * A i j) = -(∑ i, ∑ j, d i * A i j) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hanti, mul_neg]
  have hpair (i j : Fin n) : (d i - d j) * A i j ≤ (d i ^ 2 + d j ^ 2) / 2 := by
    have hsq : d i * d j ≤ (d i ^ 2 + d j ^ 2) / 2 := by nlinarith [sq_nonneg (d i - d j)]
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (glPhysicalPair_le (x i) (x j) (y i) (y j) (hx hij.le) (hy hij.le)
        (hxzero i j hij.ne) (hyzero i j hij.ne)).trans hsq
    · simp only [sub_self, zero_mul, add_self_div_two]
      exact sq_nonneg _
    · have h := glPhysicalPair_le (x j) (x i) (y j) (y i) (hx hji.le) (hy hji.le)
        (hxzero j i hji.ne) (hyzero j i hji.ne)
      have heq : (d i - d j) * A i j = (d j - d i) * A j i := by rw [hanti]; ring
      rw [heq]
      exact h.trans (by nlinarith [sq_nonneg (d i - d j)])
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) =>
    Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) => hpair i j
  have hR : (∑ i, ∑ j, (d i ^ 2 + d j ^ 2) / 2) = (n : ℝ) * ∑ i, d i ^ 2 := by
    simp_rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    ring
  rw [hR] at hsum
  simp only [sub_mul, Finset.sum_sub_distrib, hswap] at hsum
  change (∑ i, d i * (glFiniteDrift θ x i - glFiniteDrift θ y i)) ≤ _
  simp_rw [he, mul_add, Finset.sum_add_distrib]
  have hlinear : (∑ i, d i * (θ / 2 * d i)) = θ / 2 * ∑ i, d i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hlinear]
  have hinter : (∑ i, d i * ∑ j, A i j) = ∑ i, ∑ j, d i * A i j := by
    simp only [Finset.mul_sum]
  rw [hinter]
  change θ / 2 * (∑ i, d i ^ 2) + (∑ i, ∑ j, d i * A i j) ≤
    (θ + (n : ℝ)) / 2 * ∑ i, d i ^ 2
  nlinarith only [hsum]

end GLNSpde
