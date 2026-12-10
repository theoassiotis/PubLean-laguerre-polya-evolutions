module

public import OV.CanonicalProduct

@[expose] public section

open Filter Finset
open scoped Topology

namespace OV

/-- Absolute convergence of deviations of the canonical factors at every point. -/
theorem summable_norm_factor_sub_one {a : ℕ → ℝ}
    (ha : Summable (fun i => (a i) ^ 2)) (z : ℂ) :
    Summable (fun i => ‖factor (z * (a i : ℂ)) - 1‖) := by
  by_cases hz : z = 0
  · simp [hz]
  have hp : 0 < ‖z‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hz)
  have hs := (tendsto_abs_of_summable_sq ha).eventually_le_const hp
  have hb : ∀ᶠ i in atTop,
      ‖factor (z * (a i : ℂ)) - 1‖ ≤ (3 * ‖z‖ ^ 2) * (a i) ^ 2 := by
    filter_upwards [hs] with i hi
    have hn : ‖z * (a i : ℂ)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left hi (norm_nonneg _)).trans_eq
        (mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz))
    calc
      ‖factor (z * (a i : ℂ)) - 1‖ ≤ 3 * ‖z * (a i : ℂ)‖ ^ 2 := norm_factor_sub_one_le hn
      _ = (3 * ‖z‖ ^ 2) * (a i) ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
  exact (ha.mul_left (3 * ‖z‖ ^ 2)).of_norm_bounded_eventually
    (by simpa only [norm_norm, Nat.cofinite_eq_atTop] using hb)

@[simp] theorem factor_eq_zero_iff (w : ℂ) : factor w = 0 ↔ w = 1 := by
  simp only [factor, mul_eq_zero, Complex.exp_ne_zero, or_false, sub_eq_zero]
  exact eq_comm

/-- There are no spurious zeros from the infinite product convention. -/
theorem canonicalProduct_eq_zero_iff {a : ℕ → ℝ}
    (ha : Summable (fun i => (a i) ^ 2)) (z : ℂ) :
    canonicalProduct a z = 0 ↔ ∃ i, z * (a i : ℂ) = 1 := by
  constructor
  · intro hz
    by_contra hn
    have hf : ∀ i, 1 + (factor (z * (a i : ℂ)) - 1) ≠ 0 := by
      intro i
      rw [add_sub_cancel]
      exact mt (factor_eq_zero_iff _).mp (not_exists.mp hn i)
    have ht := tprod_one_add_ne_zero_of_summable hf (summable_norm_factor_sub_one ha z)
    apply ht
    simp only [add_sub_cancel]
    exact hz

  · rintro ⟨i, hi⟩
    exact tprod_of_exists_eq_zero ⟨i, (factor_eq_zero_iff _).mpr hi⟩

/-- The zeros of (1) are precisely the reciprocals of its nonzero coordinates. -/
theorem E_eq_zero_iff (ω : Parameters) (z : ℂ) :
    E ω z = 0 ↔ (∃ i, z * (ω.pos i : ℂ) = 1) ∨ (∃ i, z * (ω.neg i : ℂ) = -1) := by
  have hn : Summable (fun i => (-ω.neg i) ^ 2) := by
    simpa only [neg_sq] using ω.neg_sq_summable
  rw [E, mul_eq_zero, mul_eq_zero]
  simp only [Complex.exp_ne_zero, false_or,
    canonicalProduct_eq_zero_iff ω.pos_sq_summable, canonicalProduct_eq_zero_iff hn,
    Complex.ofReal_neg, mul_neg, neg_eq_iff_eq_neg]

end OV
