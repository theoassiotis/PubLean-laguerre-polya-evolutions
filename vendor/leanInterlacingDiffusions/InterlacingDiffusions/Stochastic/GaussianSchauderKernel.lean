module

public import InterlacingDiffusions.Stochastic.GaussianSchauderCovariance

/-! Deterministic dyadic tent-kernel identities on the unit interval.
These lemmas identify the actual covariance calculation; no Brownian kernel
identity is assumed as data. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal BigOperators Topology

namespace InterlacingDiffusions.Stochastic

/-- Finite product of matching translated hats in one block. -/
def schauderHatBlock (M : ℕ) (s t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range M, schauderHat ((M : ℝ) * s - k) * schauderHat ((M : ℝ) * t - k)

theorem schauderHatBlock_double_left (M : ℕ) (s t : ℝ)
    (hs : s ≤ 1 / 2) (_ht : t ≤ 1 / 2) :
    schauderHatBlock (2 * M) s t = schauderHatBlock M (2 * s) (2 * t) := by
  unfold schauderHatBlock
  rw [show 2 * M = M + M by omega, Finset.sum_range_add]
  have htail : (∑ k ∈ Finset.range M,
      schauderHat (((M + M : ℕ) : ℝ) * s - (M + k : ℕ)) *
        schauderHat (((M + M : ℕ) : ℝ) * t - (M + k : ℕ))) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    have harg : ((M + M : ℕ) : ℝ) * s - (M + k : ℕ) ≤ 0 := by
      have h := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ (M : ℝ) from Nat.cast_nonneg M) (show 2 * s - 1 ≤ 0 by linarith)
      push_cast
      nlinarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
    rw [schauderHat_eq_zero_of_le_zero harg, zero_mul]
  rw [htail, add_zero]
  apply Finset.sum_congr rfl
  intro k _
  congr 1 <;> congr 1 <;> push_cast <;> ring

theorem schauderHatBlock_double_right (M : ℕ) (s t : ℝ)
    (hs : 1 / 2 ≤ s) (_ht : 1 / 2 ≤ t) :
    schauderHatBlock (2 * M) s t = schauderHatBlock M (2 * s - 1) (2 * t - 1) := by
  unfold schauderHatBlock
  rw [show 2 * M = M + M by omega, Finset.sum_range_add]
  have hhead : (∑ k ∈ Finset.range M,
      schauderHat (((M + M : ℕ) : ℝ) * s - k) *
        schauderHat (((M + M : ℕ) : ℝ) * t - k)) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hk' : (k : ℝ) + 1 ≤ M := by exact_mod_cast (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
    have harg : 1 ≤ ((M + M : ℕ) : ℝ) * s - k := by
      have h := mul_nonneg (show (0 : ℝ) ≤ (M : ℝ) from Nat.cast_nonneg M) (show 0 ≤ 2 * s - 1 by linarith)
      push_cast
      nlinarith
    rw [schauderHat_eq_zero_of_one_le harg, zero_mul]
  rw [hhead, zero_add]
  apply Finset.sum_congr rfl
  intro k _
  congr 1 <;> congr 1 <;> push_cast <;> ring

theorem schauderHatBlock_double_cross (M : ℕ) (s t : ℝ)
    (hs : s ≤ 1 / 2) (ht : 1 / 2 ≤ t) : schauderHatBlock (2 * M) s t = 0 := by
  unfold schauderHatBlock
  rw [show 2 * M = M + M by omega, Finset.sum_range_add]
  have hhead : (∑ k ∈ Finset.range M,
      schauderHat (((M + M : ℕ) : ℝ) * s - k) *
        schauderHat (((M + M : ℕ) : ℝ) * t - k)) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hk' : (k : ℝ) + 1 ≤ M := by exact_mod_cast (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
    have harg : 1 ≤ ((M + M : ℕ) : ℝ) * t - k := by
      have h := mul_nonneg (show (0 : ℝ) ≤ (M : ℝ) from Nat.cast_nonneg M) (show 0 ≤ 2 * t - 1 by linarith)
      push_cast
      nlinarith
    rw [schauderHat_eq_zero_of_one_le harg, mul_zero]
  have htail : (∑ k ∈ Finset.range M,
      schauderHat (((M + M : ℕ) : ℝ) * s - (M + k : ℕ)) *
        schauderHat (((M + M : ℕ) : ℝ) * t - (M + k : ℕ))) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    have harg : ((M + M : ℕ) : ℝ) * s - (M + k : ℕ) ≤ 0 := by
      have h := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ (M : ℝ) from Nat.cast_nonneg M) (show 2 * s - 1 ≤ 0 by linarith)
      push_cast
      nlinarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
    rw [schauderHat_eq_zero_of_le_zero harg, zero_mul]
  rw [hhead, htail, add_zero]

theorem schauderHatBlock_one (s t : ℝ) : schauderHatBlock 1 s t = schauderHat s * schauderHat t := by
  simp [schauderHatBlock]

theorem schauderHat_left {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1 / 2) : schauderHat s = 2 * s := by
  unfold schauderHat
  rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]
  ring

theorem schauderHat_right {s : ℝ} (hs₀ : 1 / 2 ≤ s) (hs₁ : s ≤ 1) : schauderHat s = 2 - 2 * s := by
  unfold schauderHat
  rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
  ring

theorem schauderAmplitude_sq_succ (m : ℕ) :
    schauderAmplitude (m + 1) ^ 2 = (1 / 2) * schauderAmplitude m ^ 2 := by
  have hq : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  unfold schauderAmplitude
  rw [pow_succ (1 / Real.sqrt 2) m]
  simp_rw [mul_pow]
  rw [hq]
  ring

/-- Rewrite the literal finite covariance kernel as a finite sum of blocks. -/
theorem schauderCovariancePartial_eq_blocks (N : ℕ) (s t : ℝ) :
    schauderCovariancePartial N s t = s * t +
      ∑ m ∈ Finset.range N, schauderAmplitude m ^ 2 * schauderHatBlock (2 ^ m) s t := by
  unfold schauderCovariancePartial schauderHatBlock
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  congr 1
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using Fin.sum_univ_eq_sum_range
    (fun k : ℕ => schauderHat ((2 : ℝ) ^ m * s - k) *
      schauderHat ((2 : ℝ) ^ m * t - k)) (2 ^ m)

/-- Separate the first hat level and shift the remaining finite levels. -/
theorem schauderCovariancePartial_step (N : ℕ) (s t : ℝ) :
    schauderCovariancePartial (N + 1) s t = s * t + (1 / 4) * schauderHat s * schauderHat t +
      (1 / 2) * ∑ m ∈ Finset.range N, schauderAmplitude m ^ 2 * schauderHatBlock (2 ^ (m + 1)) s t := by
  rw [schauderCovariancePartial_eq_blocks, Finset.sum_range_succ']
  simp only [schauderAmplitude_sq_succ, pow_zero, schauderHatBlock_one]
  have hzero : schauderAmplitude 0 ^ 2 = (1 / 4 : ℝ) := by norm_num [schauderAmplitude]
  rw [hzero]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  ring

theorem schauderCovariancePartial_left (N : ℕ) {s t : ℝ}
    (hs₀ : 0 ≤ s) (hs : s ≤ 1 / 2) (ht₀ : 0 ≤ t) (ht : t ≤ 1 / 2) :
    schauderCovariancePartial (N + 1) s t =
      (1 / 2) * schauderCovariancePartial N (2 * s) (2 * t) := by
  rw [schauderCovariancePartial_step]
  have hblocks (m : ℕ) : schauderHatBlock (2 ^ (m + 1)) s t =
      schauderHatBlock (2 ^ m) (2 * s) (2 * t) := by
    simpa only [pow_succ, Nat.mul_comm] using schauderHatBlock_double_left (2 ^ m) s t hs ht
  simp_rw [hblocks]
  rw [schauderHat_left hs₀ hs, schauderHat_left ht₀ ht, schauderCovariancePartial_eq_blocks]
  ring

theorem schauderCovariancePartial_right (N : ℕ) {s t : ℝ}
    (hs : 1 / 2 ≤ s) (hs₁ : s ≤ 1) (ht : 1 / 2 ≤ t) (ht₁ : t ≤ 1) :
    schauderCovariancePartial (N + 1) s t =
      (1 / 2) + (1 / 2) * schauderCovariancePartial N (2 * s - 1) (2 * t - 1) := by
  rw [schauderCovariancePartial_step]
  have hblocks (m : ℕ) : schauderHatBlock (2 ^ (m + 1)) s t =
      schauderHatBlock (2 ^ m) (2 * s - 1) (2 * t - 1) := by
    simpa only [pow_succ, Nat.mul_comm] using schauderHatBlock_double_right (2 ^ m) s t hs ht
  simp_rw [hblocks]
  rw [schauderHat_right hs hs₁, schauderHat_right ht ht₁, schauderCovariancePartial_eq_blocks]
  ring

theorem schauderCovariancePartial_cross (N : ℕ) {s t : ℝ}
    (hs₀ : 0 ≤ s) (hs : s ≤ 1 / 2) (ht : 1 / 2 ≤ t) (ht₁ : t ≤ 1) :
    schauderCovariancePartial (N + 1) s t = s := by
  rw [schauderCovariancePartial_step]
  have hblocks (m : ℕ) : schauderHatBlock (2 ^ (m + 1)) s t = 0 := by
    simpa only [pow_succ, Nat.mul_comm] using schauderHatBlock_double_cross (2 ^ m) s t hs ht
  simp_rw [hblocks, mul_zero, Finset.sum_const_zero, mul_zero, add_zero]
  rw [schauderHat_left hs₀ hs, schauderHat_right ht ht₁]
  ring

theorem schauderCovariancePartial_symm (N : ℕ) (s t : ℝ) :
    schauderCovariancePartial N s t = schauderCovariancePartial N t s := by
  simp [schauderCovariancePartial, mul_comm]

/-- The exact finite kernel has a uniform geometric error bound on [0,1]². -/
theorem schauderCovariancePartial_error_le (N : ℕ) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    |schauderCovariancePartial N s t - min s t| ≤ (1 / 2 : ℝ) ^ N := by
  induction N generalizing s t with
  | zero =>
    simp only [schauderCovariancePartial, Finset.range_zero, Finset.sum_empty, add_zero, pow_zero]
    have hm₀ : 0 ≤ min s t := le_min hs.1 ht.1
    have hm₁ : min s t ≤ 1 := (min_le_left s t).trans hs.2
    have hp₀ : 0 ≤ s * t := mul_nonneg hs.1 ht.1
    have hp₁ : s * t ≤ 1 := by nlinarith [ht.2, mul_nonneg (sub_nonneg.mpr hs.2) ht.1]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  | succ N ih =>
    by_cases hs' : s ≤ 1 / 2
    · by_cases ht' : t ≤ 1 / 2
      · rw [schauderCovariancePartial_left N hs.1 hs' ht.1 ht']
        have hb := ih (s := 2 * s) (t := 2 * t) ⟨by linarith [hs.1], by linarith⟩
          ⟨by linarith [ht.1], by linarith⟩
        have hm : min (2 * s) (2 * t) = 2 * min s t :=
          (mul_min_of_nonneg s t (by norm_num : (0 : ℝ) ≤ 2)).symm
        have he : (1 / 2) * schauderCovariancePartial N (2 * s) (2 * t) - min s t =
            (1 / 2) * (schauderCovariancePartial N (2 * s) (2 * t) - min (2 * s) (2 * t)) := by
          rw [hm]; ring
        rw [he, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq (by rw [pow_succ]; ring)
      · rw [schauderCovariancePartial_cross N hs.1 hs' (by linarith) ht.2,
          min_eq_left (by linarith), sub_self, abs_zero]
        positivity
    · by_cases ht' : t ≤ 1 / 2
      · rw [schauderCovariancePartial_symm (N + 1) s t,
          schauderCovariancePartial_cross N ht.1 ht' (by linarith) hs.2,
          min_eq_right (by linarith), sub_self, abs_zero]
        positivity
      · rw [schauderCovariancePartial_right N (by linarith) hs.2 (by linarith) ht.2]
        have hb := ih (s := 2 * s - 1) (t := 2 * t - 1) ⟨by linarith, by linarith [hs.2]⟩
          ⟨by linarith, by linarith [ht.2]⟩
        have hm : min (2 * s - 1) (2 * t - 1) = 2 * min s t - 1 := by
          by_cases hst : s ≤ t
          · rw [min_eq_left hst, min_eq_left (by linarith)]
          · rw [min_eq_right (by linarith : t ≤ s), min_eq_right (by linarith)]
        have he : (1 / 2) + (1 / 2) * schauderCovariancePartial N (2 * s - 1) (2 * t - 1) - min s t =
            (1 / 2) * (schauderCovariancePartial N (2 * s - 1) (2 * t - 1) - min (2 * s - 1) (2 * t - 1)) := by
          rw [hm]; ring
        rw [he, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq (by rw [pow_succ]; ring)

/-- The deterministic finite tent kernels converge to the Brownian covariance
on the actual unit square. -/
theorem schauderCovariancePartial_tendsto_min {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun N => schauderCovariancePartial N s t) atTop (𝓝 (min s t)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h := squeeze_zero (fun N => abs_nonneg (schauderCovariancePartial N s t - min s t))
    (fun N => schauderCovariancePartial_error_le N hs ht)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  simpa only [Real.norm_eq_abs] using h

/-- Actual covariance of the constructed continuous Gaussian series on [0,1]. -/
theorem covariance_gaussianSchauderSeries_unit {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    cov[gaussianSchauderSeries s, gaussianSchauderSeries t; gaussianSequenceMeasure] = min s t :=
  tendsto_nhds_unique (schauderCovariancePartial_tendsto s t) (schauderCovariancePartial_tendsto_min hs ht)

end InterlacingDiffusions.Stochastic
