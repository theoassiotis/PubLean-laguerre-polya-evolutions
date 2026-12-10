import ISDE.Approximation.SplineTails
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Order.Interval.Finset.Nat

/-! The lower triangular derivative expansion in the proof of Theorem
2.36 of arXiv:2408.00717v2. Distinct knots are kept throughout this
calculation. Repeated knots are treated by the weak limit. -/

open Finset MeasureTheory
open scoped BigOperators Matrix

namespace ISDE.Approximation

/-- The window starting at `s` with `n+r+1` knots. After `r`
derivatives the base windows all have `n+1` knots. -/
noncomputable def splineWindow (b : ℕ → ℝ) (n s r : ℕ) : ℝ → ℝ :=
  explicitSpline (Finset.Ico s (s+n+r+1)) b

/-- Coefficients from repeated application of (59).
The index `j` specifies the start of the resulting base window. -/
noncomputable def splineWindowCoeff (b : ℕ → ℝ) (n : ℕ) : ℕ → ℕ → ℕ → ℝ
  | 0, s, j => if s = j then 1 else 0
  | r+1, s, j => ((n+r+1 : ℕ) : ℝ) / (b s - b (s+n+r+1)) *
      (splineWindowCoeff b n r (s+1) j - splineWindowCoeff b n r s j)

theorem splineWindowCoeff_eq_zero (b : ℕ → ℝ) (n r s j : ℕ)
    (h : j < s ∨ s+r < j) : splineWindowCoeff b n r s j = 0 := by
  induction r generalizing s with
  | zero =>
    exact ite_eq_right (by omega)
  | succ r ih =>
    rw [splineWindowCoeff, ih (s+1) (by omega), ih s (by omega), sub_self, mul_zero]

theorem splineWindowCoeff_diagonal (b : ℕ → ℝ) (n r s : ℕ) :
    splineWindowCoeff b n r s (s+r) =
      ((n+r).descFactorial r : ℝ) / ∏ i ∈ range r, (b (s+i) - b (s+n+r)) := by
  induction r generalizing s with
  | zero => simp [splineWindowCoeff]
  | succ r ih =>
    have hindex : s+(r+1) = (s+1)+r := by omega
    rw [splineWindowCoeff, splineWindowCoeff_eq_zero b n r s (s+(r+1)) (Or.inr (by omega)),
      sub_zero, hindex, ih (s+1), show n+(r+1) = (n+r)+1 by omega, Nat.succ_descFactorial_succ]
    rw [Finset.prod_range_succ']
    push_cast
    simp only [Nat.add_zero]
    rw [div_mul_div_comm]
    have he : s+n+(r+1) = s+n+r+1 := by omega
    have hf : s+1+n+r = s+n+r+1 := by omega
    have hprod : (∏ i ∈ range r, (b (s+1+i) - b (s+n+r+1))) =
        ∏ i ∈ range r, (b (s+(i+1)) - b (s+n+r+1)) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [show s+1+i = s+(i+1) by omega]
    rw [hf, he, hprod, mul_comm (b s - b (s+n+r+1))]

private theorem splineWindow_erase_first (s n r : ℕ) :
    (Ico s (s+n+(r+1)+1)).erase s = Ico (s+1) ((s+1)+n+r+1) := by
  rw [← Nat.Ico_succ_left_eq_erase_Ico]
  congr 1
  omega

private theorem splineWindow_erase_last (s n r : ℕ) :
    (Ico s (s+n+(r+1)+1)).erase (s+n+r+1) = Ico s (s+n+r+1) := by
  have he : s+n+(r+1)+1 = (s+n+r+1)+1 := by omega
  rw [he, Nat.Ico_succ_right_eq_insert_Ico (by omega), Finset.erase_insert]
  simp

/-- The actual consecutive windows in (56) obey the neighboring-tail
identity with the endpoint gap in descending order. -/
theorem integral_tail_splineWindow_sub (b : ℕ → ℝ) {n s : ℕ} (hn : 0 < n)
    (hb : Set.InjOn b (Finset.Ico s (s+n+2) : Set ℕ)) (y : ℝ) :
    (∫ x in Set.Ioi y, splineWindow b n s 0 x) -
        (∫ x in Set.Ioi y, splineWindow b n (s+1) 0 x) =
      (b s - b (s+n+1)) / (n+1 : ℕ) * splineWindow b n s 1 y := by
  let S := Finset.Ico s (s+n+2)
  have hs : s ∈ S := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have hl : s+n+1 ∈ S := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hcard : S.card = n+2 := by simp only [S, Nat.card_Ico]; omega
  have h := integral_tail_erase_sub S b hb (by omega) hs hl y
  dsimp only [S] at h
  have hc : (Finset.Ico s (s+n+2)).card - 1 = n+1 := by change S.card - 1 = _; omega
  rw [hc] at h
  have hlast := splineWindow_erase_last s n 0
  have hfirst := splineWindow_erase_first s n 0
  simp only [Nat.add_zero, Nat.add_assoc] at hlast hfirst h
  rw [hlast, hfirst] at h
  simpa only [splineWindow, Nat.add_zero, Nat.add_assoc] using h

/-- After the indicated derivatives, each row is a combination of the
base windows with start (j) between (s) and (s+r). -/
theorem iteratedDeriv_splineWindow_eq_sum (b : ℕ → ℝ) {K n : ℕ} (hn : 0 < n)
    (hb : Set.InjOn b (Set.Iio (n+K))) {y : ℝ} (hy : ∀ i < n+K, y ≠ b i)
    (r s : ℕ) (h : s+r < K) :
    iteratedDeriv r (splineWindow b n s r) y =
      ∑ j : Fin K, splineWindowCoeff b n r s j.val * splineWindow b n j.val 0 y := by
  induction r generalizing s with
  | zero =>
    have hs : s < K := by omega
    rw [iteratedDeriv_zero]
    change _ = ∑ j : Fin K, (if s = j.val then 1 else 0) * _
    rw [Finset.sum_eq_single (⟨s, hs⟩ : Fin K)]
    · simp
    · intro j _ hj
      rw [ite_eq_right (fun h => hj (Fin.ext h.symm)), zero_mul]
    · simp
  | succ r ih =>
    let S := Ico s (s+n+(r+1)+1)
    have hS : ↑S ⊆ Set.Iio (n+K) := by
      intro i hi
      have := (Finset.mem_Ico.mp (show i ∈ S from hi)).2
      exact Set.mem_Iio.mpr (by omega)
    have hs : s ∈ S := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have hl : s+n+r+1 ∈ S := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hcard : S.card = n+r+2 := by
      rw [show S = Ico s (s+n+(r+1)+1) from rfl, Nat.card_Ico]
      omega
    unfold splineWindow at *
    rw [iteratedDeriv_explicitSpline_eq_deletions S b (hb.mono hS) hs hl (by omega)
      (by omega) r (fun i hi => hy i (hS hi)),
      splineWindow_erase_first, splineWindow_erase_last,
      ih (s+1) (by omega), ih s (by omega)]
    have hc : S.card - 1 = n+r+1 := by omega
    rw [hc, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [splineWindowCoeff, mul_assoc, sub_mul]

/-- The change of rows in the spline determinant. The highest window of
row `i` starts at `i`. All smaller windows form a lower triangular
coefficient matrix. -/
theorem det_iteratedDeriv_splineWindows (b : ℕ → ℝ) {K n : ℕ} (hn : 0 < n)
    (hb : Set.InjOn b (Set.Iio (n+K))) (x : Fin K → ℝ)
    (hx : ∀ j, ∀ i < n+K, x j ≠ b i) :
    (Matrix.of (fun (i j : Fin K) => iteratedDeriv i.val (splineWindow b n 0 i.val) (x j))).det =
      (∏ i : Fin K, ((n+i.val).descFactorial i.val : ℝ) /
        ∏ l ∈ range i.val, (b l - b (n+i.val))) *
      (Matrix.of (fun (i j : Fin K) => splineWindow b n i.val 0 (x j))).det := by
  let L : Matrix (Fin K) (Fin K) ℝ :=
    Matrix.of (fun i j => splineWindowCoeff b n i.val 0 j.val)
  let M : Matrix (Fin K) (Fin K) ℝ :=
    Matrix.of (fun i j => splineWindow b n i.val 0 (x j))
  have hEq : Matrix.of (fun (i j : Fin K) => iteratedDeriv i.val (splineWindow b n 0 i.val) (x j)) =
      L * M := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, L, M]
    exact iteratedDeriv_splineWindow_eq_sum b hn hb (hx j) i.val 0 (by simp)
  have hL : L.IsLowerTriangular := by
    intro i j hij
    exact splineWindowCoeff_eq_zero b n i.val 0 j.val (Or.inr (by simpa using hij))
  rw [hEq, Matrix.det_mul, Matrix.det_of_isLowerTriangular L hL]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  simpa [L] using splineWindowCoeff_diagonal b n i.val 0

end ISDE.Approximation
