module

public import OrbitalBeta.Foundations.OVApproximation

/-! Signed interlacing contracts the separately ordered positive and negative
coordinates. Zero padding is explicit; no strictness or nonzero entry is used. -/
@[expose] public section
noncomputable section
open scoped BigOperators
namespace OrbitalBeta.Foundations
open Draft

/-- Decreasing positive coordinates, padded by zero. -/
def rowPositiveAt {N : ℕ} (a : Row N) (k : ℕ) : ℝ :=
  if h : k < N then max (a.val ⟨k,h⟩) 0 else 0

/-- Decreasing absolute negative coordinates, padded by zero. -/
def rowNegativeAt {N : ℕ} (a : Row N) (k : ℕ) : ℝ :=
  if h : k < N then max (-a.val (⟨k,h⟩ : Fin N).rev) 0 else 0

theorem rowPositiveAt_nonneg {N : ℕ} (a : Row N) (k : ℕ) : 0 ≤ rowPositiveAt a k := by
  unfold rowPositiveAt
  split_ifs <;> first | exact le_max_right _ _ | exact le_rfl

theorem rowNegativeAt_nonneg {N : ℕ} (a : Row N) (k : ℕ) : 0 ≤ rowNegativeAt a k := by
  unfold rowNegativeAt
  split_ifs <;> first | exact le_max_right _ _ | exact le_rfl

theorem rowPositiveAt_le_of_interlaces {N : ℕ} {a : Row N} {b : Row (N+1)}
    (h : Interlaces a b) (k : ℕ) : rowPositiveAt a k ≤ rowPositiveAt b k := by
  by_cases hk : k < N
  · have hk' : k < N+1 := by omega
    simp only [rowPositiveAt, dite_eq_left hk, dite_eq_left hk']
    exact max_le_max (h ⟨k,hk⟩).2 le_rfl
  · simpa only [rowPositiveAt, dite_eq_right hk] using rowPositiveAt_nonneg b k

theorem rowNegativeAt_le_of_interlaces {N : ℕ} {a : Row N} {b : Row (N+1)}
    (h : Interlaces a b) (k : ℕ) : rowNegativeAt a k ≤ rowNegativeAt b k := by
  by_cases hk : k < N
  · have hk' : k < N+1 := by omega
    simp only [rowNegativeAt, dite_eq_left hk, dite_eq_left hk']
    have he : ((⟨k,hk⟩ : Fin N).rev).succ = (⟨k,hk'⟩ : Fin (N+1)).rev := by
      apply Fin.ext
      simp only [Fin.val_succ, Fin.val_rev]
      omega
    exact max_le_max (neg_le_neg (by simpa only [he] using (h (⟨k,hk⟩ : Fin N).rev).1)) le_rfl
  · simpa only [rowNegativeAt, dite_eq_right hk] using rowNegativeAt_nonneg b k

theorem sum_rowParts_sq {N : ℕ} (a : Row N) :
    (∑ i : Fin N, rowPositiveAt a i.val ^ 2) +
      (∑ i : Fin N, rowNegativeAt a i.val ^ 2) = ∑ i, a.val i ^ 2 := by
  have hn : (∑ i : Fin N, rowNegativeAt a i.val ^ 2) =
      ∑ i : Fin N, max (-a.val i) 0 ^ 2 := by
    simpa only [rowNegativeAt, dite_eq_left (Fin.is_lt _), Fin.revPerm_apply] using
      Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin N)) (fun i => max (-a.val i) 0 ^ 2)
  rw [hn, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [rowPositiveAt, dite_eq_left i.is_lt]
  by_cases hi : 0 ≤ a.val i
  · simp [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi)]
  · simp [max_eq_right (le_of_not_ge hi), max_eq_left (neg_nonneg.mpr (le_of_not_ge hi))]

theorem sum_rowParts_sq_padded {N : ℕ} (a : Row N) :
    (∑ i : Fin (N+1), rowPositiveAt a i.val ^ 2) +
      (∑ i : Fin (N+1), rowNegativeAt a i.val ^ 2) = ∑ i, a.val i ^ 2 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simpa only [Fin.val_castSucc, Fin.val_last, rowPositiveAt, rowNegativeAt,
    dite_eq_right (Nat.lt_irrefl N), zero_pow (by decide : (2:ℕ) ≠ 0), add_zero] using sum_rowParts_sq a

/-- The squared distance of both zero-padded signed coordinate families is
charged to the lost square mass. This is the alpha-coordinate formulation. -/
theorem interlaces_signedParts_sq_distance_le {N : ℕ} {a : Row N} {b : Row (N+1)}
    (h : Interlaces a b) :
    (∑ i : Fin (N+1), (rowPositiveAt b i.val - rowPositiveAt a i.val)^2) +
      (∑ i : Fin (N+1), (rowNegativeAt b i.val - rowNegativeAt a i.val)^2) ≤
        (∑ i, b.val i ^ 2) - ∑ i, a.val i ^ 2 := by
  have scalar {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) : (x-y)^2 ≤ x^2-y^2 := by
    nlinarith [mul_nonneg hy (sub_nonneg.mpr hxy)]
  have hp := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin (N+1)) _ =>
    scalar (rowPositiveAt_nonneg a i.val) (rowPositiveAt_le_of_interlaces h i.val))
  have hn := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin (N+1)) _ =>
    scalar (rowNegativeAt_nonneg a i.val) (rowNegativeAt_le_of_interlaces h i.val))
  have hb := sum_rowParts_sq b
  have ha := sum_rowParts_sq_padded a
  simp only [Finset.sum_sub_distrib] at hp hn
  linarith

theorem interlaces_square_sum_le {N : ℕ} {a : Row N} {b : Row (N+1)}
    (h : Interlaces a b) : (∑ i, a.val i ^ 2) ≤ ∑ i, b.val i ^ 2 := by
  have hp : 0 ≤ ∑ i : Fin (N+1), (rowPositiveAt b i.val - rowPositiveAt a i.val)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn : 0 ≤ ∑ i : Fin (N+1), (rowNegativeAt b i.val - rowNegativeAt a i.val)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith [interlaces_signedParts_sq_distance_le h]

theorem rowPositiveAt_antitone {N : ℕ} (a : Row N) : Antitone (rowPositiveAt a) := by
  intro i j hij
  by_cases hj : j < N
  · have hi : i < N := lt_of_le_of_lt hij hj
    simp only [rowPositiveAt, dite_eq_left hi, dite_eq_left hj]
    exact max_le_max (a.property hij) le_rfl
  · simpa only [rowPositiveAt, dite_eq_right hj] using rowPositiveAt_nonneg a i

theorem rowNegativeAt_antitone {N : ℕ} (a : Row N) : Antitone (rowNegativeAt a) := by
  intro i j hij
  by_cases hj : j < N
  · have hi : i < N := lt_of_le_of_lt hij hj
    simp only [rowNegativeAt, dite_eq_left hi, dite_eq_left hj]
    apply max_le_max _ le_rfl
    exact neg_le_neg (a.property (Fin.rev_le_rev.mpr hij))
  · simpa only [rowNegativeAt, dite_eq_right hj] using rowNegativeAt_nonneg a i

/-- The actual sorted tuple obtained by adjoining one exact zero. -/
def zeroPaddedRow {N : ℕ} (a : Row N) : Row (N+1) := sortedRow (Fin.lastCases 0 a.val)

private def reverseExceptLast (N : ℕ) : Equiv.Perm (Fin (N+1)) :=
  Function.Involutive.toPerm (Fin.lastCases (Fin.last N) (fun i : Fin N => i.rev.castSucc)) (by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp)

/-- Positive coordinates of the actual sorted padded tuple are the padded
positive coordinates of the original tuple, including zero multiplicities. -/
theorem zeroPaddedRow_positivePart {N : ℕ} (a : Row N) (i : Fin (N+1)) :
    max ((zeroPaddedRow a).val i) 0 = rowPositiveAt a i.val := by
  let x : Fin (N+1) → ℝ := Fin.lastCases 0 a.val
  let f : Fin (N+1) → ℝ := fun j => max (x j) 0
  let s : Equiv.Perm (Fin (N+1)) := Fin.revPerm.trans (Tuple.sort x)
  have hf (j : Fin (N+1)) : f j = rowPositiveAt a j.val := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp [f, x, rowPositiveAt]
    · simp [f, x, rowPositiveAt, k.is_lt]
  have hs : Antitone (f ∘ s) := by
    intro j k hjk
    exact max_le_max ((zeroPaddedRow a).property hjk) le_rfl
  have hi : Antitone (f ∘ Equiv.refl _) := by
    simpa only [Function.comp_def, Equiv.refl_apply, hf] using
      (show Antitone (fun j : Fin (N+1) => rowPositiveAt a j.val) from
        fun _ _ h => rowPositiveAt_antitone a h)
  exact (congrFun (Tuple.unique_antitone hs hi) i).trans (hf i)

/-- Negative coordinates in reverse order obey the same exact padding rule. -/
theorem zeroPaddedRow_negativePart {N : ℕ} (a : Row N) (i : Fin (N+1)) :
    max (-(zeroPaddedRow a).val i.rev) 0 = rowNegativeAt a i.val := by
  let x : Fin (N+1) → ℝ := Fin.lastCases 0 a.val
  let f : Fin (N+1) → ℝ := fun j => max (-x j) 0
  let s : Equiv.Perm (Fin (N+1)) := Fin.revPerm.trans (Tuple.sort x)
  let r := reverseExceptLast N
  have hf (j : Fin (N+1)) : f (r j) = rowNegativeAt a j.val := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp [f, x, r, reverseExceptLast, Function.Involutive.toPerm, rowNegativeAt]
    · simp [f, x, r, reverseExceptLast, Function.Involutive.toPerm, rowNegativeAt, k.is_lt]
  have hs : Antitone (f ∘ (Fin.revPerm.trans s)) := by
    intro j k hjk
    apply max_le_max _ le_rfl
    exact neg_le_neg ((zeroPaddedRow a).property (Fin.rev_le_rev.mpr hjk))
  have hr : Antitone (f ∘ r) := by
    simpa only [Function.comp_def, hf] using
      (show Antitone (fun j : Fin (N+1) => rowNegativeAt a j.val) from
        fun _ _ h => rowNegativeAt_antitone a h)
  exact (congrFun (Tuple.unique_antitone hs hr) i).trans (hf i)

/-- The sorted zero-padded row has exactly the original square mass. -/
theorem sum_zeroPaddedRow_sq {N : ℕ} (a : Row N) :
    (∑ i, (zeroPaddedRow a).val i ^ 2) = ∑ i, a.val i ^ 2 := by
  calc
    _ = ∑ i : Fin (N+1), (Fin.lastCases (0 : ℝ) a.val i)^2 :=
      sortedRow_sum_comp (Fin.lastCases 0 a.val) (fun r => r^2)
    _ = _ := by
      rw [Fin.sum_univ_castSucc]
      simp

/-- Actual Euclidean squared-distance bound for the sorted zero-padded lower
row. No positivity, simple spectrum, or nonempty-rank assumption is needed. -/
theorem interlaces_zeroPaddedRow_sq_distance_le {N : ℕ} {a : Row N} {b : Row (N+1)}
    (h : Interlaces a b) :
    (∑ i, (b.val i - (zeroPaddedRow a).val i)^2) ≤
      (∑ i, b.val i ^ 2) - ∑ i, a.val i ^ 2 := by
  have hterm (i : Fin (N+1)) :
      (b.val i - (zeroPaddedRow a).val i)^2 ≤ b.val i ^ 2 - (zeroPaddedRow a).val i ^ 2 := by
    have hp : max ((zeroPaddedRow a).val i) 0 ≤ max (b.val i) 0 := by
      rw [zeroPaddedRow_positivePart]
      simpa only [rowPositiveAt, dite_eq_left i.is_lt] using rowPositiveAt_le_of_interlaces h i.val
    have hn : max (-(zeroPaddedRow a).val i) 0 ≤ max (-b.val i) 0 := by
      have he := rowNegativeAt_le_of_interlaces h i.rev.val
      rw [← zeroPaddedRow_negativePart] at he
      simp only [rowNegativeAt, dite_eq_left i.rev.is_lt] at he
      change max (-(zeroPaddedRow a).val i.rev.rev) 0 ≤ max (-b.val i.rev.rev) 0 at he
      simpa only [Fin.rev_rev] using he
    by_cases hy : 0 ≤ (zeroPaddedRow a).val i
    · rw [max_eq_left hy] at hp
      by_cases hx : 0 ≤ b.val i
      · rw [max_eq_left hx] at hp
        nlinarith [mul_nonneg hy (sub_nonneg.mpr hp)]
      · rw [max_eq_right (le_of_not_ge hx)] at hp
        have hz : (zeroPaddedRow a).val i = 0 := le_antisymm hp hy
        simp [hz]
    · have hy' := le_of_not_ge hy
      rw [max_eq_left (neg_nonneg.mpr hy')] at hn
      by_cases hx : b.val i ≤ 0
      · rw [max_eq_left (neg_nonneg.mpr hx)] at hn
        nlinarith [mul_nonneg (neg_nonneg.mpr hy') (sub_nonneg.mpr hn)]
      · rw [max_eq_right (neg_nonpos.mpr (le_of_not_ge hx))] at hn
        have hz : (zeroPaddedRow a).val i = 0 := by linarith
        simp [hz]
  have he := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  simpa only [Finset.sum_sub_distrib, sum_zeroPaddedRow_sq] using he

end OrbitalBeta.Foundations
