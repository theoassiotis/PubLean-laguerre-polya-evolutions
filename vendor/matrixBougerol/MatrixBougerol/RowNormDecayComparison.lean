module

public import MatrixBougerol.RowNormDecayFiniteSum

/-! Deterministic logarithmic rates under square-norm equivalence and their
actual eventual exponential bounds. No stochastic assumption is used. -/

@[expose] public section

open Set Filter
open scoped NNReal Topology

namespace MatrixBougerol.RowNormDecayComparison

theorem square_comparable_log_rate
    (g r : ℝ≥0 → ℝ) (C D L : ℝ) (hC : 0 < C) (hD : 0 < D)
    (hg : ∀ t, 0 < g t) (hr : ∀ t, 0 < r t)
    (hlo : ∀ t, r t ≤ C * g t ^ 2) (hhi : ∀ t, g t ^ 2 ≤ D * r t)
    (hlim : Tendsto (fun t : ℝ≥0 => Real.log (r t) / (t : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun t : ℝ≥0 => Real.log (g t) / (t : ℝ)) atTop (𝓝 (L/2)) := by
  have hbound : ∀ᶠ t : ℝ≥0 in atTop,
      (Real.log (r t) / (t : ℝ) - Real.log C / (t : ℝ)) / 2 ≤ Real.log (g t) / (t : ℝ) ∧
      Real.log (g t) / (t : ℝ) ≤ (Real.log (r t) / (t : ℝ) + Real.log D / (t : ℝ)) / 2 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with t ht
    have ht0 : 0 < (t : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one ht)
    have hl := div_le_div_of_nonneg_right (Real.log_le_log (hr t) (hlo t)) ht0.le
    have hu := div_le_div_of_nonneg_right (Real.log_le_log (sq_pos_of_pos (hg t)) (hhi t)) ht0.le
    rw [Real.log_mul hC.ne' (pow_ne_zero 2 (hg t).ne'), Real.log_pow] at hl
    rw [Real.log_mul hD.ne' (hr t).ne', Real.log_pow] at hu
    simp only [add_div, mul_div_assoc, Nat.cast_ofNat] at hl hu
    constructor <;> linarith
  have hC0 : Tendsto (fun t : ℝ≥0 => Real.log C / (t : ℝ)) atTop (𝓝 0) :=
    (NNReal.tendsto_coe_atTop.mpr tendsto_id).const_div_atTop _
  have hD0 : Tendsto (fun t : ℝ≥0 => Real.log D / (t : ℝ)) atTop (𝓝 0) :=
    (NNReal.tendsto_coe_atTop.mpr tendsto_id).const_div_atTop _
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun t : ℝ≥0 => (Real.log (r t) / (t : ℝ) - Real.log C / (t : ℝ)) / 2)
    (h := fun t : ℝ≥0 => (Real.log (r t) / (t : ℝ) + Real.log D / (t : ℝ)) / 2)
  · simpa only [sub_zero] using (hlim.sub hC0).div_const 2
  · simpa only [add_zero] using (hlim.add hD0).div_const 2
  · exact hbound.mono fun _ h => h.1
  · exact hbound.mono fun _ h => h.2

/-- Every strict upper bound for the logarithmic rate is an eventual
pointwise exponential upper bound, including paths with zero values. -/
theorem eventually_le_exp_of_log_rate
    (g : ℝ≥0 → ℝ) (L b : ℝ)
    (hlim : Tendsto (fun t : ℝ≥0 => Real.log (g t) / (t : ℝ)) atTop (𝓝 L))
    (hb : L < b) : ∀ᶠ t : ℝ≥0 in atTop, g t ≤ Real.exp (b * (t : ℝ)) := by
  filter_upwards [(tendsto_order.mp hlim).2 b hb, eventually_ge_atTop (1 : ℝ≥0)] with t h ht
  have ht0 : 0 < (t : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one ht)
  by_cases hp : 0 < g t
  · rw [← Real.exp_log hp]
    exact Real.exp_le_exp.mpr ((div_lt_iff₀ ht0).mp h).le
  · exact (le_of_not_gt hp).trans (Real.exp_pos _).le

/-- A negative rate gives a genuine exponentially decreasing envelope. -/
theorem exists_eventual_exponential_decay
    (g : ℝ≥0 → ℝ) (L : ℝ)
    (hlim : Tendsto (fun t : ℝ≥0 => Real.log (g t) / (t : ℝ)) atTop (𝓝 L))
    (hL : L < 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℝ≥0 in atTop, g t ≤ Real.exp (-c * (t : ℝ)) := by
  refine ⟨-L/2, by linarith, ?_⟩
  have h := eventually_le_exp_of_log_rate g L (L/2) hlim (by linarith)
  simpa only [neg_div, neg_neg] using h

end MatrixBougerol.RowNormDecayComparison
