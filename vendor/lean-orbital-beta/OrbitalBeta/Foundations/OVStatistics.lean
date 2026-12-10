module

public import OrbitalBeta.Foundations.Omega





@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology

namespace OrbitalBeta.Foundations

open Draft

theorem continuous_arrayEntry (n : ℕ) (j : Fin (n + 1)) :
    Continuous (fun a : Array => (a n).val j) :=
  (continuous_apply j).comp (continuous_subtype_val.comp (continuous_apply n))

theorem measurable_arrayEntry (n : ℕ) (j : Fin (n + 1)) :
    Measurable (fun a : Array => (a n).val j) :=
  (measurable_pi_apply j).comp (measurable_subtype_coe.comp (measurable_pi_apply n))

theorem continuous_rowSum (N : ℕ) : Continuous (rowSum : Row N → ℝ) := by
  unfold rowSum
  exact continuous_finsetSum _ fun j _ => (continuous_apply j).comp continuous_subtype_val

theorem measurable_rowSum (N : ℕ) : Measurable (rowSum : Row N → ℝ) := by
  unfold rowSum
  exact Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).comp measurable_subtype_coe

theorem continuous_diagonal (n : ℕ) : Continuous (fun a : Array => diagonal a n) := by
  cases n with
  | zero => exact (continuous_rowSum 1).comp (continuous_apply 0)
  | succ n =>
    exact ((continuous_rowSum (n + 2)).comp (continuous_apply (n + 1))).sub
      ((continuous_rowSum (n + 1)).comp (continuous_apply n))

theorem measurable_diagonal (n : ℕ) : Measurable (fun a : Array => diagonal a n) := by
  cases n with
  | zero => exact (measurable_rowSum 1).comp (measurable_pi_apply 0)
  | succ n =>
    exact ((measurable_rowSum (n + 2)).comp (measurable_pi_apply (n + 1))).sub
      ((measurable_rowSum (n + 1)).comp (measurable_pi_apply n))

theorem continuous_alphaPlusAt (n k : ℕ) :
    Continuous (fun a : Array => alphaPlusAt a n k) := by
  unfold alphaPlusAt
  split_ifs with h
  · exact ((continuous_arrayEntry n ⟨k, h⟩).max continuous_const).div_const _
  · exact continuous_const

theorem measurable_alphaPlusAt (n k : ℕ) :
    Measurable (fun a : Array => alphaPlusAt a n k) := by
  unfold alphaPlusAt
  split_ifs with h
  · exact ((measurable_arrayEntry n ⟨k, h⟩).max measurable_const).div_const _
  · exact measurable_const

theorem continuous_alphaMinusAt (n k : ℕ) :
    Continuous (fun a : Array => alphaMinusAt a n k) := by
  unfold alphaMinusAt
  split_ifs with h
  · exact (((continuous_arrayEntry n ⟨n - k, by omega⟩).neg).max continuous_const).div_const _
  · exact continuous_const

theorem measurable_alphaMinusAt (n k : ℕ) :
    Measurable (fun a : Array => alphaMinusAt a n k) := by
  unfold alphaMinusAt
  split_ifs with h
  · exact (((measurable_arrayEntry n ⟨n - k, by omega⟩).neg).max measurable_const).div_const _
  · exact measurable_const

theorem continuous_gamma1At (n : ℕ) : Continuous (fun a : Array => gamma1At a n) := by
  exact ((continuous_rowSum (n + 1)).comp (continuous_apply n)).div_const _

theorem measurable_gamma1At (n : ℕ) : Measurable (fun a : Array => gamma1At a n) := by
  exact ((measurable_rowSum (n + 1)).comp (measurable_pi_apply n)).div_const _

theorem continuous_deltaAt (n : ℕ) : Continuous (fun a : Array => deltaAt a n) := by
  unfold deltaAt
  exact continuous_finsetSum _ fun j _ =>
    (((continuous_apply j).comp
      (continuous_subtype_val.comp (continuous_apply n))).div_const _).pow 2

theorem measurable_deltaAt (n : ℕ) : Measurable (fun a : Array => deltaAt a n) := by
  unfold deltaAt
  exact Finset.measurable_sum _ fun j _ =>
    (((measurable_pi_apply j).comp
      (measurable_subtype_coe.comp (measurable_pi_apply n))).div_const _).pow_const 2

theorem ovLimit_unique {a : Array} {ω η : Omega}
    (hω : OVLimit a ω) (hη : OVLimit a η) : ω = η := by
  apply deltaCoordinates_injective
  apply Prod.ext
  · exact funext fun k => tendsto_nhds_unique (hω.1 k) (hη.1 k)
  · apply Prod.ext
    · exact funext fun k => tendsto_nhds_unique (hω.2.1 k) (hη.2.1 k)
    · exact Prod.ext (tendsto_nhds_unique hω.2.2.1 hη.2.2.1)
        (tendsto_nhds_unique hω.2.2.2 hη.2.2.2)

theorem alphaPlusAt_nonneg (a : Array) (n k : ℕ) : 0 ≤ alphaPlusAt a n k := by
  unfold alphaPlusAt
  split_ifs
  · exact div_nonneg (le_max_right _ _) (Nat.cast_nonneg _)
  · exact le_rfl

theorem alphaMinusAt_nonneg (a : Array) (n k : ℕ) : 0 ≤ alphaMinusAt a n k := by
  unfold alphaMinusAt
  split_ifs
  · exact div_nonneg (le_max_right _ _) (Nat.cast_nonneg _)
  · exact le_rfl

theorem alphaPlusAt_antitone (a : Array) (n : ℕ) : Antitone (alphaPlusAt a n) := by
  intro i j hij
  by_cases hj : j < n + 1
  · have hi : i < n + 1 := lt_of_le_of_lt hij hj
    simp only [alphaPlusAt, dite_eq_left hi, dite_eq_left hj]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact max_le_max ((a n).property hij) le_rfl
  · simpa only [alphaPlusAt, dite_eq_right hj] using alphaPlusAt_nonneg a n i

theorem alphaMinusAt_antitone (a : Array) (n : ℕ) : Antitone (alphaMinusAt a n) := by
  intro i j hij
  by_cases hj : j < n + 1
  · have hi : i < n + 1 := lt_of_le_of_lt hij hj
    simp only [alphaMinusAt, dite_eq_left hi, dite_eq_left hj]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply max_le_max _ le_rfl
    apply neg_le_neg
    exact (a n).property (by simpa using Nat.sub_le_sub_left hij n)
  · simpa only [alphaMinusAt, dite_eq_right hj] using alphaMinusAt_nonneg a n i

theorem deltaAt_nonneg (a : Array) (n : ℕ) : 0 ≤ deltaAt a n :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem deltaAt_eq_sum_alphaAt_sq (a : Array) (n : ℕ) :
    deltaAt a n = (∑ k : Fin (n + 1), (alphaPlusAt a n k)^2) +
      ∑ k : Fin (n + 1), (alphaMinusAt a n k)^2 := by
  have hm : (∑ k : Fin (n + 1), (alphaMinusAt a n k)^2) =
      ∑ k : Fin (n + 1), (max (- (a n).val k) 0 / (n + 1 : ℕ))^2 := by
    simpa only [alphaMinusAt, dite_eq_left (Fin.is_lt _), Fin.revPerm_apply, Fin.rev,
      Nat.add_sub_add_right] using
      (Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (n + 1)))
        (fun k => (max (- (a n).val k) 0 / (n + 1 : ℕ))^2))
  rw [hm, ← Finset.sum_add_distrib]
  unfold deltaAt
  apply Finset.sum_congr rfl
  intro j _
  simp only [alphaPlusAt, dite_eq_left j.is_lt]
  by_cases hj : 0 ≤ (a n).val j
  · simp [max_eq_left hj, max_eq_right (neg_nonpos.mpr hj)]
  · simp [max_eq_right (le_of_not_ge hj), max_eq_left (neg_nonneg.mpr (le_of_not_ge hj)),
      neg_div]

theorem sum_alphaAt_sq_le_deltaAt (a : Array) (n m : ℕ) :
    (∑ k ∈ Finset.range m, (alphaPlusAt a n k)^2) +
      (∑ k ∈ Finset.range m, (alphaMinusAt a n k)^2) ≤ deltaAt a n := by
  rw [deltaAt_eq_sum_alphaAt_sq,
    Fin.sum_univ_eq_sum_range (fun k => (alphaPlusAt a n k)^2),
    Fin.sum_univ_eq_sum_range (fun k => (alphaMinusAt a n k)^2)]
  apply add_le_add
  · by_cases h : m ≤ n + 1
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ => sq_nonneg _
    · apply le_of_eq
      symm
      apply Finset.sum_subset (Finset.range_mono (le_of_not_ge h))
      intro k _ hk
      simp only [Finset.mem_range, not_lt] at hk
      simp [alphaPlusAt, not_lt.mpr hk]
  · by_cases h : m ≤ n + 1
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ => sq_nonneg _
    · apply le_of_eq
      symm
      apply Finset.sum_subset (Finset.range_mono (le_of_not_ge h))
      intro k _ hk
      simp only [Finset.mem_range, not_lt] at hk
      simp [alphaMinusAt, not_lt.mpr hk]

end OrbitalBeta.Foundations
