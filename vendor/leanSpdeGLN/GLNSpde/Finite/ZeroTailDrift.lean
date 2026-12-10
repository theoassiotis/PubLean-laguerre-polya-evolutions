module

public import GLNSpde.Finite.Trace

/-! Boundary drift estimates for the zero tail in the finite GL particle
system (7) of arXiv:2605.06429v1. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal

namespace GLNSpde

open Draft

/-- The terminal block of a decreasing finite row, starting at rank `k`. -/
def glTailIndices (n k : ℕ) : Finset (Fin n) := Finset.univ.filter (fun i => k ≤ i.val)

/-- Its nonnegative total mass. -/
noncomputable def glTailMass {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ i ∈ glTailIndices n k, x i

theorem glTailMass_nonneg {n : ℕ} (k : ℕ) (x : WPlus n) : 0 ≤ glTailMass k x.val :=
  Finset.sum_nonneg fun i _ => x.property.2 i

/-- Internal pair interactions cancel on every selected set. All remaining
interactions couple the selected block to its complement. -/
theorem sum_glFiniteDrift_subset (θ : ℝ) {n : ℕ} (s : Finset (Fin n)) (x : Fin n → ℝ) :
    (∑ i ∈ s, glFiniteDrift θ x i) = θ / 2 * (∑ i ∈ s, x i) +
      ∑ i ∈ s, ∑ j ∈ Finset.univ \ s, x i * x j / (x i - x j) := by
  let A (i j : Fin n) := x i * x j / (x i - x j)
  have hdiag (i : Fin n) : A i i = 0 := by simp [A]
  have hfull (i : Fin n) : (∑ j ∈ Finset.univ.erase i, A i j) = ∑ j, A i j := by
    have h := Finset.sum_erase_add Finset.univ (A i) (Finset.mem_univ i)
    simpa only [hdiag, add_zero] using h
  have hanti (i j : Fin n) : A j i = -A i j := by
    unfold A
    rw [show x j - x i = -(x i - x j) by ring, div_neg, mul_comm (x j)]
  have hzero : (∑ i ∈ s, ∑ j ∈ s, A i j) = 0 := by
    have h : (∑ i ∈ s, ∑ j ∈ s, A i j) = -(∑ i ∈ s, ∑ j ∈ s, A i j) := by
      calc
        _ = ∑ i ∈ s, ∑ j ∈ s, A j i := Finset.sum_comm
        _ = ∑ i ∈ s, ∑ j ∈ s, -A i j := Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => hanti i j
        _ = _ := by simp only [Finset.sum_neg_distrib]
    linarith
  have hsplit (i : Fin n) : (∑ j, A i j) = (∑ j ∈ s, A i j) +
      (∑ j ∈ Finset.univ \ s, A i j) := by
    exact (Finset.sum_add_sum_compl s (A i)).symm
  simp only [glFiniteDrift, finiteInteraction, add_zero, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  change θ / 2 * (∑ i ∈ s, x i) + (∑ i ∈ s, ∑ j ∈ Finset.univ.erase i, A i j) = _
  simp only [hfull, hsplit, Finset.sum_add_distrib, hzero, zero_add]
  rfl

/-- The terminal block has no inward drift from larger ranks. The estimate
includes ties because the finite equation uses totalized division. -/
theorem sum_glFiniteDrift_tail_le (θ : ℝ) {n : ℕ} (k : ℕ) (x : WPlus n) :
    (∑ i ∈ glTailIndices n k, glFiniteDrift θ x.val i) ≤ θ / 2 * glTailMass k x.val := by
  rw [sum_glFiniteDrift_subset]
  apply add_le_of_nonpos_right
  apply Finset.sum_nonpos
  intro i hi
  apply Finset.sum_nonpos
  intro j hj
  have hik : k ≤ i.val := (Finset.mem_filter.mp hi).2
  have hjk : ¬k ≤ j.val := by
    intro h
    exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
  have hji : j ≤ i := by exact_mod_cast ((Nat.lt_of_not_ge hjk).le.trans hik)
  exact div_nonpos_of_nonneg_of_nonpos (mul_nonneg (x.property.2 i) (x.property.2 j))
    (sub_nonpos.mpr (x.property.1 hji))

theorem glTailMass_eq_zero_iff {n : ℕ} (k : ℕ) (x : WPlus n) :
    glTailMass k x.val = 0 ↔ ∀ i, k ≤ i.val → x.val i = 0 := by
  rw [glTailMass, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => x.property.2 i)]
  simp [glTailIndices]

end GLNSpde
