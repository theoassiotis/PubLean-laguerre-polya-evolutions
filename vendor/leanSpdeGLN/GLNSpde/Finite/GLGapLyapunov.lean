module

public import GLNSpde.Finite.PositiveLogChamber
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Finite cross-gap Lyapunov functions for Proposition 2.5, following the
cut decomposition in arXiv:2408.00717v2, Theorem 4.3. -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace GLNSpde
open Draft

variable {n : ℕ}

/-- The negative logarithm of the product of relative gaps between the
first `k` particles and the remaining ones, written as a sum. -/
def glCrossGapLyapunov (k : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k),
    ∑ j ∈ Finset.univ.filter (fun j : Fin n => k ≤ j.val), -Real.log (1 - x j / x i)

private theorem neg_log_one_sub_le (r δ : ℝ) (hr : 0 ≤ r) (hδ : 0 < δ)
    (hd : δ ≤ 1 - r) : -Real.log (1 - r) ≤ r / δ := by
  have hp : 0 < 1 - r := hδ.trans_le hd
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h
  refine h.trans ?_
  have he : (1 - r)⁻¹ - 1 = r / (1 - r) := by field_simp; ring
  rw [he]
  exact div_le_div_of_nonneg_left hr hδ hd

private theorem crossGap_term_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hba : b < a) :
    0 ≤ -Real.log (1 - b / a) :=
  neg_nonneg.mpr (Real.log_nonpos (by linarith [(div_lt_one ha).mpr hba])
    (sub_le_self _ (div_nonneg hb ha.le)))

/-- The paper's finite barrier is nonnegative on all positive strict rows. -/
theorem glCrossGapLyapunov_nonneg (k : ℕ) (x : StrictWPlus n) :
    0 ≤ glCrossGapLyapunov k x.val.val := by
  apply Finset.sum_nonneg
  intro i hi
  apply Finset.sum_nonneg
  intro j hj
  have hij : i < j := ((Finset.mem_filter.mp hi).2).trans_le (Finset.mem_filter.mp hj).2
  exact crossGap_term_nonneg (x.property.2 i) (x.property.2 j).le (x.property.1 hij)

/-- A uniform bound on the starting value from a bottom cutoff on the
leading particles, a common relative cross-gap margin and the total mass. -/
theorem glCrossGapLyapunov_le_of_mass (k : ℕ) (x : StrictWPlus n) {m δ : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hmin : ∀ i : Fin n, i.val < k → m ≤ x.val.val i)
    (hgap : ∀ i j : Fin n, i.val < k → k ≤ j.val → δ ≤ 1 - x.val.val j / x.val.val i) :
    glCrossGapLyapunov k x.val.val ≤ (k : ℝ) * (∑ j, x.val.val j) / (m * δ) := by
  let a := x.val.val
  let U := Finset.univ.filter (fun i : Fin n => i.val < k)
  let L := Finset.univ.filter (fun i : Fin n => k ≤ i.val)
  have hU : U.card ≤ k := by
    rw [← Finset.card_range k]
    apply Finset.card_le_card_of_injOn (fun i : Fin n => i.val) (t := Finset.range k)
    · intro i hi
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · exact Fin.val_injective.injOn
  have hbot : ∑ j ∈ L, a j ≤ ∑ j, a j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => (x.property.2 j).le
  have hden := mul_pos hm hδ
  have hmass : 0 ≤ (∑ j, a j) / (m * δ) := by
    exact div_nonneg (Finset.sum_nonneg fun j _ => (x.property.2 j).le) hden.le
  change (∑ i ∈ U, ∑ j ∈ L, -Real.log (1 - a j / a i)) ≤ (k : ℝ) * (∑ j, a j) / (m * δ)
  calc
    _ ≤ ∑ i ∈ U, (∑ j, a j) / (m * δ) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i.val < k := (Finset.mem_filter.mp hi).2
      calc
        _ ≤ ∑ j ∈ L, a j / (m * δ) := by
          apply Finset.sum_le_sum
          intro j hj
          have hj' : k ≤ j.val := (Finset.mem_filter.mp hj).2
          refine (neg_log_one_sub_le _ _ (div_nonneg (x.property.2 j).le (x.property.2 i).le)
            hδ (hgap i j hi' hj')).trans ?_
          rw [div_div]
          exact div_le_div_of_nonneg_left (x.property.2 j).le hden
            (mul_le_mul_of_nonneg_right (hmin i hi') hδ.le)
        _ ≤ _ := by
          rw [← Finset.sum_div]
          exact div_le_div_of_nonneg_right hbot hden.le
    _ = (U.card : ℝ) * ((∑ j, a j) / (m * δ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hU) hmass

/-- A single relative cross-gap controls the corresponding barrier from
below. The adjacent pair at the cut is the case used in the stopping bound. -/
theorem neg_log_crossGap_le_glCrossGapLyapunov (k : ℕ) (x : StrictWPlus n)
    (i j : Fin n) (hi : i.val < k) (hj : k ≤ j.val) :
    -Real.log (1 - x.val.val j / x.val.val i) ≤ glCrossGapLyapunov k x.val.val := by
  have hterm (a b : Fin n) (ha : a.val < k) (hb : k ≤ b.val) :
      0 ≤ -Real.log (1 - x.val.val b / x.val.val a) :=
    crossGap_term_nonneg (x.property.2 a) (x.property.2 b).le (x.property.1 (ha.trans_le hb))
  refine (Finset.single_le_sum (fun b hb => hterm i b hi (Finset.mem_filter.mp hb).2)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)).trans ?_
  exact Finset.single_le_sum (fun a ha => Finset.sum_nonneg fun b hb =>
    hterm a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

/-- The cross terms with two upper-block labels, paired in the upper
labels, are nonpositive. -/
theorem glCrossGap_upperPair (a b c : ℝ) (hab : b < a) (hcb : c < b) :
    c * b / ((a - b) * (c - b)) + c * a / ((b - a) * (c - a)) =
      -(c ^ 2) / ((a - c) * (b - c)) := by
  have h₁ : a - b ≠ 0 := sub_ne_zero.mpr hab.ne'
  have h₂ : b - c ≠ 0 := sub_ne_zero.mpr hcb.ne'
  have h₃ : a - c ≠ 0 := sub_ne_zero.mpr (hcb.trans hab).ne'
  field_simp [h₁, h₂, h₃, sub_ne_zero.mpr hab.ne, sub_ne_zero.mpr hcb.ne,
    sub_ne_zero.mpr (hcb.trans hab).ne]
  <;> ring

/-- The cross terms with two lower-block labels, paired in the lower
labels, are nonpositive on positive rows. -/
theorem glCrossGap_lowerPair (a b c : ℝ) (hba : b < a) (hcb : c < b) :
    b * c / ((a - c) * (b - c)) + c * b / ((a - b) * (c - b)) =
      -(b * c) / ((a - c) * (a - b)) := by
  have h₁ : a - b ≠ 0 := sub_ne_zero.mpr hba.ne'
  have h₂ : b - c ≠ 0 := sub_ne_zero.mpr hcb.ne'
  have h₃ : a - c ≠ 0 := sub_ne_zero.mpr (hcb.trans hba).ne'
  field_simp [h₁, h₂, h₃, sub_ne_zero.mpr hcb.ne]
  <;> ring

end GLNSpde
