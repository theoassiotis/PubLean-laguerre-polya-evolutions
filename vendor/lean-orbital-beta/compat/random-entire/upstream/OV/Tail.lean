module

public import OV.CanonicalProduct
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

@[expose] public section

open Filter Finset
open scoped Topology

namespace OV

/-- The logarithmic tail after removing its linear and quadratic terms. -/
noncomputable def quadraticRemainder (w : ℂ) : ℂ :=
  Complex.log (1 - w) + w + w ^ 2 / 2

/-- Uniform cubic control of the logarithmic remainder. -/
theorem norm_quadraticRemainder_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖quadraticRemainder w‖ ≤ ‖w‖ ^ 3 := by
  have hw' : ‖-w‖ < 1 := by rw [norm_neg]; linarith
  have h := Complex.norm_log_sub_logTaylor_le 2 hw'
  have ht : Complex.logTaylor 3 (-w) = -w - w ^ 2 / 2 := by
    simp [Complex.logTaylor, Finset.sum_range_succ]
    ring
  have hi : (1 - ‖w‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith : 0 < 1 - ‖w‖) (by norm_num : (0 : ℝ) < 2)]
    linarith
  calc
    ‖quadraticRemainder w‖ = ‖Complex.log (1 + -w) - Complex.logTaylor 3 (-w)‖ := by
      rw [ht]
      congr 1
      simp only [quadraticRemainder, sub_eq_add_neg]
      ring
    _ ≤ ‖w‖ ^ 3 * (1 - ‖w‖)⁻¹ / 3 := by convert h using 1; norm_num
    _ ≤ ‖w‖ ^ 3 * 2 / 3 := by gcongr
    _ ≤ ‖w‖ ^ 3 := by nlinarith [pow_nonneg (norm_nonneg w) 3]

/-- Genus-two factor used only as an intermediate tool for the proof. -/
noncomputable def quadraticFactor (w : ℂ) : ℂ :=
  (1 - w) * Complex.exp (w + w ^ 2 / 2)

theorem quadraticFactor_eq_exp_remainder {w : ℂ} (hw : ‖w‖ < 1) :
    quadraticFactor w = Complex.exp (quadraticRemainder w) := by
  have hn : 1 - w ≠ 0 := by
    intro h
    have : w = 1 := (sub_eq_zero.mp h).symm
    simp only [this, norm_one, lt_self_iff_false] at hw
  rw [quadraticRemainder, Complex.exp_add, Complex.exp_add, Complex.exp_log hn,
    quadraticFactor, Complex.exp_add]
  ring

/-- Removing the quadratic term makes factor deviations cubic. -/
theorem norm_quadraticFactor_sub_one_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖quadraticFactor w - 1‖ ≤ 2 * ‖w‖ ^ 3 := by
  have hr := norm_quadraticRemainder_le hw
  have hr' : ‖quadraticRemainder w‖ ≤ 1 := by
    have hcube : ‖w‖ ^ 3 ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ (norm_nonneg w) hw 3
    exact hr.trans (hcube.trans (by norm_num))
  rw [quadraticFactor_eq_exp_remainder (by linarith)]
  exact (Complex.norm_exp_sub_one_le hr').trans (mul_le_mul_of_nonneg_left hr (by norm_num))

/-- The bound used after separating any finite set of large factors. No distinction
between simple and repeated reciprocal roots is needed in this estimate. -/
theorem sum_remainder_le {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    {z : ℂ} {η : ℝ} (_hη : 0 ≤ η)
    (ha : ∀ i ∈ s, |a i| ≤ η) (hsmall : ‖z‖ * η ≤ 1 / 2) :
    ‖∑ i ∈ s, quadraticRemainder (z * (a i : ℂ))‖ ≤
      ‖z‖ ^ 3 * η * ∑ i ∈ s, (a i) ^ 2 := by
  calc
    _ ≤ ∑ i ∈ s, ‖quadraticRemainder (z * (a i : ℂ))‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, ‖z‖ ^ 3 * η * (a i) ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      have hw : ‖z * (a i : ℂ)‖ ≤ 1 / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left (ha i hi) (norm_nonneg _)).trans hsmall
      calc
        _ ≤ ‖z * (a i : ℂ)‖ ^ 3 := norm_quadraticRemainder_le hw
        _ = ‖z‖ ^ 3 * |a i| * (a i) ^ 2 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
          rw [show |a i| ^ 3 = |a i| * (a i) ^ 2 by rw [pow_succ, sq_abs]; ring]
          ring
        _ ≤ ‖z‖ ^ 3 * η * (a i) ^ 2 := by gcongr; exact ha i hi
    _ = _ := by rw [Finset.mul_sum]

end OV
