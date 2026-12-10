import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Preorder.Finite

/-! The virtual-row determinant used in (101)–(102) of arXiv:2408.00717v2, §3.2. -/

open scoped BigOperators

namespace ISDE.Finite

/-- The positive step matrix with a final virtual row of ones. -/
noncomputable def interlacingIndicatorMatrix {N : ℕ} (xs : Fin N → ℝ) (ys : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j => Fin.lastCases 1 (fun k => if xs k < ys j then 1 else 0) i

@[simp] theorem interlacingIndicatorMatrix_castSucc {N : ℕ} (xs : Fin N → ℝ)
    (ys : Fin (N + 1) → ℝ) (i : Fin N) (j : Fin (N + 1)) :
    interlacingIndicatorMatrix xs ys i.castSucc j = if xs i < ys j then 1 else 0 := by
  simp [interlacingIndicatorMatrix]

@[simp] theorem interlacingIndicatorMatrix_last {N : ℕ} (xs : Fin N → ℝ)
    (ys : Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    interlacingIndicatorMatrix xs ys (Fin.last N) j = 1 := by
  simp [interlacingIndicatorMatrix]

private theorem lt_iff_lt_count {n : ℕ} {ys : Fin n → ℝ} (hy : Antitone ys) (x : ℝ) (j : Fin n) :
    x < ys j ↔ j.val < (Finset.univ.filter fun k => x < ys k).card := by
  constructor
  · intro hj
    have hsub : Finset.Iic j ⊆ Finset.univ.filter fun k => x < ys k := by
      intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hj.trans_le (hy (Finset.mem_Iic.mp hk))⟩
    have hc := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hc
    omega
  · contrapose!
    intro hj
    have hsub : (Finset.univ.filter fun k => x < ys k) ⊆ Finset.Iio j := by
      intro k hk
      refine Finset.mem_Iio.mpr (lt_of_not_ge fun hjk => ?_)
      exact (not_lt_of_ge (hj.trans' (hy hjk))) (Finset.mem_filter.mp hk).2
    simpa only [Fin.card_Iio] using Finset.card_le_card hsub

/-- The determinant is the indicator of interlacing with the strictness of
the step kernel `1_{x<y}`. The formula includes weakly ordered rows. -/
theorem det_interlacingIndicatorMatrix {N : ℕ} (xs : Fin N → ℝ) (ys : Fin (N + 1) → ℝ)
    (hx : Antitone xs) (hy : Antitone ys) :
    (interlacingIndicatorMatrix xs ys).det =
      if (∀ i : Fin N, xs i < ys i.castSucc ∧ ys i.succ ≤ xs i) then 1 else 0 := by
  classical
  let m (i : Fin N) := (Finset.univ.filter fun j => xs i < ys j).card
  have hstep (i : Fin N) (j : Fin (N + 1)) : xs i < ys j ↔ j.val < m i :=
    lt_iff_lt_count hy (xs i) j
  have helem (i : Fin N) (j : Fin (N + 1)) :
      interlacingIndicatorMatrix xs ys i.castSucc j = if j.val < m i then 1 else 0 := by
    simp only [interlacingIndicatorMatrix_castSucc, hstep]
  have hinterlace (i : Fin N) :
      xs i < ys i.castSucc ∧ ys i.succ ≤ xs i ↔ m i = i.val + 1 := by
    rw [hstep, ← not_lt, hstep]
    simp only [Fin.val_castSucc, Fin.val_succ, not_lt]
    omega
  split_ifs with h
  · have hm (i : Fin N) : m i = i.val + 1 := (hinterlace i).mp (h i)
    have htri : (interlacingIndicatorMatrix xs ys).IsLowerTriangular := by
      intro i j hij
      change i < j at hij
      refine Fin.lastCases ?_ (fun k => ?_) i hij
      · intro hj
        exact (not_lt_of_ge (Fin.le_last j) hj).elim
      · intro hj
        rw [helem, hm, ite_eq_right]
        exact Nat.not_lt_of_ge hj
    rw [Matrix.det_of_isLowerTriangular _ htri]
    apply Finset.prod_eq_one
    intro i _
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp
    · simp [helem, hm]
  · by_contra hdet
    have hpos (i : Fin N) : 0 < m i := by
      by_contra! hzero
      apply hdet
      apply Matrix.det_eq_zero_of_row_eq_zero i.castSucc
      intro j
      rw [helem, ite_eq_right]
      omega
    have hlt (i : Fin N) : m i < N + 1 := by
      by_contra! hall
      apply hdet
      apply Matrix.det_zero_of_row_eq (Fin.castSucc_ne_last i)
      funext j
      rw [helem, interlacingIndicatorMatrix_last, ite_eq_left (j.isLt.trans_le hall)]
    have hmono : Monotone m := by
      intro i k hik
      apply Finset.card_le_card
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, (hx hik).trans_lt (Finset.mem_filter.mp hj).2⟩
    have hstrict : StrictMono m := by
      intro i k hik
      refine lt_of_le_of_ne (hmono hik.le) fun heq => hdet ?_
      have hne : i.castSucc ≠ k.castSucc := fun e => hik.ne (Fin.castSucc_inj.mp e)
      apply Matrix.det_zero_of_row_eq hne
      funext j
      rw [helem, helem, heq]
    let f (i : Fin N) : Fin N := ⟨m i - 1, by have := hlt i; have := hpos i; omega⟩
    have hf : StrictMono f := by
      intro i j hij
      change m i - 1 < m j - 1
      have := hstrict hij
      have := hpos i
      omega
    apply h
    intro i
    apply (hinterlace i).mpr
    have he := congrArg Fin.val (hf.apply_eq (x := i))
    change m i - 1 = i.val at he
    have := hpos i
    omega

/-- The signed step matrix as printed, with virtual row unchanged and an
explicit sign from the first `N` rows. -/
theorem det_signed_interlacingIndicatorMatrix {N : ℕ} (xs : Fin N → ℝ) (ys : Fin (N + 1) → ℝ)
    (hx : Antitone xs) (hy : Antitone ys) :
    (Matrix.of fun (i j : Fin (N + 1)) =>
      Fin.lastCases (1 : ℝ) (fun k => if xs k < ys j then -1 else 0) i).det =
      (-1 : ℝ) ^ N * (if (∀ i : Fin N, xs i < ys i.castSucc ∧ ys i.succ ≤ xs i) then 1 else 0) := by
  let s : Fin (N + 1) → ℝ := Fin.lastCases 1 (fun _ => -1)
  have hs : (∏ i, s i) = (-1 : ℝ) ^ N := by
    simp [s, Fin.prod_univ_castSucc]
  have hentry : (Matrix.of fun (i j : Fin (N + 1)) =>
      Fin.lastCases (1 : ℝ) (fun k => if xs k < ys j then -1 else 0) i) =
      Matrix.of fun i j => s i * interlacingIndicatorMatrix xs ys i j := by
    ext i j
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp [s]
    · by_cases h : xs k < ys j <;> simp [s, h]
  rw [hentry, Matrix.det_mul_column, hs, det_interlacingIndicatorMatrix xs ys hx hy]

/-- Away from equalities between the two rows, the opposite endpoint
conventions select the same interlacing configurations. -/
theorem interlacingIndicators_eq_of_cross_ne {N : ℕ} (xs : Fin N → ℝ) (ys : Fin (N + 1) → ℝ)
    (hne : ∀ i j, xs i ≠ ys j) :
    (if (∀ i : Fin N, xs i < ys i.castSucc ∧ ys i.succ ≤ xs i) then (1 : ℝ) else 0) =
      if (∀ i : Fin N, xs i ≤ ys i.castSucc ∧ ys i.succ < xs i) then 1 else 0 := by
  have he : (∀ i : Fin N, xs i < ys i.castSucc ∧ ys i.succ ≤ xs i) ↔
      ∀ i : Fin N, xs i ≤ ys i.castSucc ∧ ys i.succ < xs i := by
    constructor <;> intro h i
    · exact ⟨(h i).1.le, lt_of_le_of_ne (h i).2 (hne i i.succ).symm⟩
    · exact ⟨lt_of_le_of_ne (h i).1 (hne i i.castSucc), (h i).2.le⟩
  simp only [he]

/-- The determinant agrees with the weak interlacing indicator in (101)
away from equalities between the two rows. -/
theorem det_interlacingIndicatorMatrix_eq_weak_of_cross_ne {N : ℕ}
    (xs : Fin N → ℝ) (ys : Fin (N + 1) → ℝ) (hx : Antitone xs) (hy : Antitone ys)
    (hne : ∀ i j, xs i ≠ ys j) :
    (interlacingIndicatorMatrix xs ys).det =
      if (∀ i : Fin N, ys i.succ ≤ xs i ∧ xs i ≤ ys i.castSucc) then 1 else 0 := by
  have he : (∀ i : Fin N, xs i < ys i.castSucc ∧ ys i.succ ≤ xs i) ↔
      ∀ i : Fin N, ys i.succ ≤ xs i ∧ xs i ≤ ys i.castSucc := by
    constructor <;> intro h i
    · exact ⟨(h i).2, (h i).1.le⟩
    · exact ⟨lt_of_le_of_ne (h i).2 (hne i i.castSucc), (h i).1⟩
  simp only [det_interlacingIndicatorMatrix xs ys hx hy, he]

end ISDE.Finite
