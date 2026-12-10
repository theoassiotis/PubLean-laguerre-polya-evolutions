module

public import GLNSpde.Finite.GLGapLyapunov
public import GLNSpde.Finite.LogParticleDrift

/-! The interaction signs in the no-immigration version of the stopped
logarithmic barriers in the proof of Proposition 2.5. -/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace GLNSpde
open Draft

variable {n : ℕ}

/-- The three-label summand in the drift of a cross-gap logarithm. It
vanishes at a repeated label because one denominator is zero. -/
def glCrossGapTriple (x : Fin n → ℝ) (i j l : Fin n) : ℝ :=
  x j * x l / ((x i - x l) * (x j - x l))

private theorem sum_pair_nonpos {I : Type*} (S : Finset I) (f : I → I → ℝ)
    (h : ∀ a ∈ S, ∀ b ∈ S, f a b + f b a ≤ 0) :
    (∑ a ∈ S, ∑ b ∈ S, f a b) ≤ 0 := by
  have hp : (∑ a ∈ S, ∑ b ∈ S, (f a b + f b a)) ≤ 0 :=
    Finset.sum_nonpos fun a ha => Finset.sum_nonpos fun b hb => h a ha b hb
  have hswap : (∑ a ∈ S, ∑ b ∈ S, f b a) = ∑ a ∈ S, ∑ b ∈ S, f a b := Finset.sum_comm
  simp_rw [Finset.sum_add_distrib] at hp
  rw [hswap] at hp
  linarith only [hp]

/-- All triple terms in the cross-cut barrier drift sum to a nonpositive
quantity. This is the same two-block pairing as in ISDE Theorem 4.3. -/
theorem glCrossGapTriple_sum_nonpos (k : ℕ) (x : StrictWPlus n) :
    let U := Finset.univ.filter (fun i : Fin n => i.val < k)
    let L := Finset.univ.filter (fun i : Fin n => k ≤ i.val)
    (∑ i ∈ U, ∑ j ∈ L, ∑ l, glCrossGapTriple x.val.val i j l) ≤ 0 := by
  let a := x.val.val
  let U := Finset.univ.filter (fun i : Fin n => i.val < k)
  let L := Finset.univ.filter (fun i : Fin n => k ≤ i.val)
  change (∑ i ∈ U, ∑ j ∈ L, ∑ l, glCrossGapTriple a i j l) ≤ 0
  have hcross (i : Fin n) (hi : i ∈ U) (j : Fin n) (hj : j ∈ L) : a j < a i :=
    x.property.1 ((Finset.mem_filter.mp hi).2.trans_le (Finset.mem_filter.mp hj).2)
  have hsplit (i j : Fin n) : (∑ l, glCrossGapTriple a i j l) =
      (∑ l ∈ U, glCrossGapTriple a i j l) + (∑ l ∈ L, glCrossGapTriple a i j l) := by
    simpa only [U, L, not_lt] using (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun l : Fin n => l.val < k) (glCrossGapTriple a i j)).symm
  simp_rw [hsplit, Finset.sum_add_distrib]
  apply add_nonpos
  · rw [Finset.sum_comm]
    apply Finset.sum_nonpos
    intro j hj
    apply sum_pair_nonpos
    intro i hi l hl
    by_cases he : i = l
    · simp [he, glCrossGapTriple]
    · rcases lt_or_gt_of_ne (x.property.1.injective.ne he) with h | h
      · change glCrossGapTriple a i j l + glCrossGapTriple a l j i ≤ 0
        rw [add_comm, glCrossGapTriple, glCrossGapTriple, glCrossGap_upperPair _ _ _ h (hcross i hi j hj)]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
          (mul_nonneg (sub_nonneg.mpr (hcross l hl j hj).le) (sub_nonneg.mpr (hcross i hi j hj).le))
      · change glCrossGapTriple a i j l + glCrossGapTriple a l j i ≤ 0
        rw [glCrossGapTriple, glCrossGapTriple, glCrossGap_upperPair _ _ _ h (hcross l hl j hj)]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
          (mul_nonneg (sub_nonneg.mpr (hcross i hi j hj).le) (sub_nonneg.mpr (hcross l hl j hj).le))
  · apply Finset.sum_nonpos
    intro i hi
    apply sum_pair_nonpos
    intro j hj l hl
    by_cases he : j = l
    · simp [he, glCrossGapTriple]
    · rcases lt_or_gt_of_ne (x.property.1.injective.ne he) with h | h
      · change glCrossGapTriple a i j l + glCrossGapTriple a i l j ≤ 0
        rw [add_comm, glCrossGapTriple, glCrossGapTriple, glCrossGap_lowerPair _ _ _ (hcross i hi l hl) h]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (x.property.2 l).le (x.property.2 j).le))
          (mul_nonneg (sub_nonneg.mpr (hcross i hi j hj).le) (sub_nonneg.mpr (hcross i hi l hl).le))
      · change glCrossGapTriple a i j l + glCrossGapTriple a i l j ≤ 0
        rw [glCrossGapTriple, glCrossGapTriple, glCrossGap_lowerPair _ _ _ (hcross i hi j hj) h]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (x.property.2 j).le (x.property.2 l).le))
          (mul_nonneg (sub_nonneg.mpr (hcross i hi l hl).le) (sub_nonneg.mpr (hcross i hi j hj).le))

/-- GL counterpart of the source coordinate logarithmic lower drift
estimate. Only the preceding labels contribute a negative summand. -/
theorem glLogPhysicalDrift_lower_of_relativeGaps (θ : ℝ) (x : StrictWPlus n) (i : Fin n)
    {δ : ℝ} (hδ : 0 < δ)
    (hprev : ∀ j : Fin n, j < i → δ ≤ 1 - x.val.val i / x.val.val j) :
    (θ - 1) / 2 - (i.val : ℝ) / δ ≤ glFiniteDrift θ x.val.val i / x.val.val i - 1 / 2 := by
  let a := x.val.val
  have hi : 0 < a i := x.property.2 i
  have he : glFiniteDrift θ a i / a i - 1 / 2 =
      (θ - 1) / 2 + ∑ j, a j / (a i - a j) := by
    unfold glFiniteDrift finiteInteraction
    simp only [add_zero, add_div, Finset.sum_div, mul_div_cancel_right₀ _ hi.ne']
    have hi' (j : Fin n) : a i * a j / (a i - a j) / a i = a j / (a i - a j) := by
      rw [div_div, mul_comm (a i - a j), ← div_div, mul_div_cancel_left₀ _ hi.ne']
    simp_rw [hi']
    rw [← Finset.sum_erase_add Finset.univ (fun j => a j / (a i - a j)) (Finset.mem_univ i)]
    simp only [sub_self, div_zero, add_zero]
    ring
  change _ ≤ glFiniteDrift θ a i / a i - 1 / 2
  rw [he]
  have hsum : (∑ j : Fin n, -(if j < i then δ⁻¹ else 0)) ≤ ∑ j, a j / (a i - a j) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j < i
    · simp only [if_pos hj]
      have hj' : 0 < a j := x.property.2 j
      have hg : 0 < a j - a i := sub_pos.mpr (x.property.1 hj)
      have hp := hprev j hj
      have hq : δ ≤ (a j - a i) / a j := by rw [sub_div, div_self hj'.ne']; exact hp
      have hr := (one_div_le_one_div_of_le hδ hq)
      rw [one_div_div] at hr
      rw [show a i - a j = -(a j - a i) by ring, div_neg, ← one_div]
      exact neg_le_neg hr
    · simp only [if_neg hj, neg_zero]
      apply div_nonneg (x.property.2 j).le
      exact sub_nonneg.mpr (x.property.1.antitone (le_of_not_gt hj))
  have hc : (∑ j : Fin n, -(if j < i then δ⁻¹ else 0)) = -(i.val : ℝ) / δ := by
    rw [Finset.sum_neg_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun j : Fin n => j < i)).card = i.val := by
      change (Finset.univ.filter (fun j : Fin n => j.val < i.val)).card = i.val
      rw [Fin.card_filter_val_lt, min_eq_right i.isLt.le]
    rw [hcard, div_eq_mul_inv, neg_mul]
  rw [hc] at hsum
  simpa only [neg_div, sub_eq_add_neg] using add_le_add_right hsum ((θ - 1) / 2)

end GLNSpde
