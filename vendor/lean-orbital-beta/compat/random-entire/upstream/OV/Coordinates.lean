module

public import OV.Definitions

@[expose] public section

open Filter Finset
open scoped Topology

namespace OV
namespace Tuple

theorem pos_ordered {N : ℕ} (x : Tuple N) : Antitone x.pos := by
  intro i j hij
  by_cases hj : j < N
  · have hi : i < N := lt_of_le_of_lt hij hj
    simp only [pos, dite_eq_left hi, dite_eq_left hj]
    exact max_le_max (x.ordered hij) le_rfl
  · simpa only [pos, dite_eq_right hj] using x.pos_nonneg i

theorem neg_ordered {N : ℕ} (x : Tuple N) : Antitone x.neg := by
  intro i j hij
  by_cases hj : j < N
  · have hi : i < N := lt_of_le_of_lt hij hj
    simp only [neg, dite_eq_left hi, dite_eq_left hj]
    exact max_le_max (neg_le_neg (x.ordered (by change N - 1 - j ≤ N - 1 - i; omega))) le_rfl
  · simpa only [neg, dite_eq_right hj] using x.neg_nonneg i

/-- The two signs partition the square of every reciprocal root. -/
theorem max_sq_split (t : ℝ) : (max t 0) ^ 2 + (max (-t) 0) ^ 2 = t ^ 2 := by
  rcases le_total t 0 with h | h
  · rw [max_eq_right h, max_eq_left (_root_.neg_nonneg.mpr h)]
    ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    ring

@[simp] theorem pos_fin {N : ℕ} (x : Tuple N) (i : Fin N) :
    x.pos i = max (x.x i) 0 := by simp [pos, i.isLt]

@[simp] theorem neg_fin {N : ℕ} (x : Tuple N) (i : Fin N) :
    x.neg i = max (-x.x i.rev) 0 := by
  simp only [neg, dite_eq_left i.isLt]
  congr 2
  congr 1
  apply Fin.ext
  simp only [Fin.val_rev]
  omega

theorem sumSq_split {N : ℕ} (x : Tuple N) :
    (∑ i : Fin N, (x.pos i) ^ 2) + (∑ i : Fin N, (x.neg i) ^ 2) = x.sumSq := by
  simp only [pos_fin, neg_fin]
  have he := Equiv.sum_comp Fin.revPerm (fun i : Fin N => (max (-x.x i) 0) ^ 2)
  change (∑ i : Fin N, (max (-x.x i.rev) 0) ^ 2) = _ at he
  rw [he]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => max_sq_split (x.x i))

/-- Each positive coordinate has its square controlled by the total square sum. -/
theorem pos_sq_le_sumSq {N : ℕ} (x : Tuple N) (i : ℕ) : (x.pos i) ^ 2 ≤ x.sumSq := by
  by_cases hi : i < N
  · have h := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin N))) =>
      sq_nonneg (x.pos j)) (Finset.mem_univ (⟨i, hi⟩ : Fin N))
    have hneg : 0 ≤ ∑ j : Fin N, (x.neg j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have := x.sumSq_split
    exact h.trans (by linarith)
  · simp only [pos, dite_eq_right hi, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact x.sumSq_nonneg

theorem neg_sq_le_sumSq {N : ℕ} (x : Tuple N) (i : ℕ) : (x.neg i) ^ 2 ≤ x.sumSq := by
  by_cases hi : i < N
  · have h := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin N))) =>
      sq_nonneg (x.neg j)) (Finset.mem_univ (⟨i, hi⟩ : Fin N))
    have hpos : 0 ≤ ∑ j : Fin N, (x.pos j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have := x.sumSq_split
    exact h.trans (by linarith)
  · simp only [neg, dite_eq_right hi, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact x.sumSq_nonneg

/-- Summing a zero-padded sequence past its tuple size adds only zeros. -/
theorem padded_sum_le {N : ℕ} (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hz : ∀ i, N ≤ i → a i = 0) (n : ℕ) :
    ∑ i ∈ range n, a i ≤ ∑ i ∈ range N, a i := by
  rcases le_total n N with h | h
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun i _ _ => ha i)
  · apply le_of_eq
    exact (Finset.sum_subset (Finset.range_mono h) (by
      intro i _ hi
      exact hz i (by simpa only [mem_range, not_lt] using hi))).symm

theorem partial_sq_le_sumSq {N : ℕ} (x : Tuple N) (n : ℕ) :
    (∑ i ∈ range n, (x.pos i) ^ 2) + (∑ i ∈ range n, (x.neg i) ^ 2) ≤ x.sumSq := by
  have hp := padded_sum_le (N := N) (fun i => (x.pos i) ^ 2) (fun _ => sq_nonneg _)
    (fun i hi => by simp [x.pos_of_ge hi]) n
  have hn := padded_sum_le (N := N) (fun i => (x.neg i) ^ 2) (fun _ => sq_nonneg _)
    (fun i hi => by simp [x.neg_of_ge hi]) n
  have he := x.sumSq_split
  rw [Fin.sum_univ_eq_sum_range (fun i => (x.pos i) ^ 2) N,
    Fin.sum_univ_eq_sum_range (fun i => (x.neg i) ^ 2) N] at he
  exact (add_le_add hp hn).trans_eq he

/-- Ordering gives a uniform quantitative bound on the reciprocal-root tail. -/
theorem pos_rank_sq_le {N : ℕ} (x : Tuple N) (i : ℕ) :
    (i + 1 : ℝ) * (x.pos i) ^ 2 ≤ x.sumSq := by
  have hp : (i + 1 : ℝ) * (x.pos i) ^ 2 ≤ ∑ j ∈ range (i + 1), (x.pos j) ^ 2 := by
    calc
      (i + 1 : ℝ) * (x.pos i) ^ 2 = ∑ _j ∈ range (i + 1), (x.pos i) ^ 2 := by simp
      _ ≤ ∑ j ∈ range (i + 1), (x.pos j) ^ 2 := by
        apply Finset.sum_le_sum
        intro j hj
        exact pow_le_pow_left₀ (x.pos_nonneg i) (x.pos_ordered (by have := Finset.mem_range.mp hj; omega)) 2
  have hn : 0 ≤ ∑ j ∈ range (i + 1), (x.neg j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact hp.trans (by have := x.partial_sq_le_sumSq (i + 1); linarith)

theorem neg_rank_sq_le {N : ℕ} (x : Tuple N) (i : ℕ) :
    (i + 1 : ℝ) * (x.neg i) ^ 2 ≤ x.sumSq := by
  have hp : (i + 1 : ℝ) * (x.neg i) ^ 2 ≤ ∑ j ∈ range (i + 1), (x.neg j) ^ 2 := by
    calc
      (i + 1 : ℝ) * (x.neg i) ^ 2 = ∑ _j ∈ range (i + 1), (x.neg i) ^ 2 := by simp
      _ ≤ ∑ j ∈ range (i + 1), (x.neg j) ^ 2 := by
        apply Finset.sum_le_sum
        intro j hj
        exact pow_le_pow_left₀ (x.neg_nonneg i) (x.neg_ordered (by have := Finset.mem_range.mp hj; omega)) 2
  have hn : 0 ≤ ∑ j ∈ range (i + 1), (x.pos j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact hp.trans (by have := x.partial_sq_le_sumSq (i + 1); linarith)

end Tuple
end OV
