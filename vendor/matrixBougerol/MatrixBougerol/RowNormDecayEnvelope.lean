module

public import MatrixBougerol.RowNormDecayIntegrability

/-! Continuous compact prefixes promote eventual exponential decay to a
global envelope with a fixed deterministic rate and a path-dependent constant. -/

@[expose] public section

open Set Filter MeasureTheory Matrix
open scoped NNReal Topology BigOperators Matrix.Norms.L2Operator
open MatrixBougerol.RowNormDecayComparison MatrixBougerol.RowNormDecay
open MatrixBougerol.MultiplicativeRowEnergy

namespace MatrixBougerol.RowNormDecayEnvelope

theorem global_envelope_of_eventual_exponential_decay
    {E : Type*} [NormedAddCommGroup E] (f : ℝ≥0 → E) (hf : Continuous f) (c : ℝ)
    (hdecay : ∀ᶠ t : ℝ≥0 in atTop, ‖f t‖ ≤ Real.exp (-c * (t : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ≥0, ‖f t‖ ≤ C * Real.exp (-c * (t : ℝ)) := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp hdecay
  let F := fun t : ℝ≥0 => ‖f t‖ * Real.exp (c * (t : ℝ))
  have hec : Continuous (fun t : ℝ≥0 => c * (t : ℝ)) := continuous_const.mul continuous_subtype_val
  have hFc : Continuous F := hf.norm.mul (Real.continuous_exp.comp hec)
  obtain ⟨D, hD⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn hFc.continuousOn
  have hcancel (t : ℝ≥0) : Real.exp (-c * (t : ℝ)) * Real.exp (c * (t : ℝ)) = 1 := by
    rw [← Real.exp_add]
    rw [show -c * (t : ℝ) + c * (t : ℝ) = 0 by ring, Real.exp_zero]
  have hb (t : ℝ≥0) : F t ≤ max 1 D := by
    by_cases ht : t ≤ T
    · exact ((le_abs_self (F t)).trans (hD t ⟨bot_le, ht⟩)).trans (le_max_right _ _)
    · have hh := mul_le_mul_of_nonneg_right (hT t (le_of_not_ge ht)) (Real.exp_pos (c * (t : ℝ))).le
      rw [hcancel] at hh
      exact hh.trans (le_max_left _ _)
  refine ⟨max 1 D, le_trans zero_le_one (le_max_left _ _), fun t => ?_⟩
  calc
    _ = F t * Real.exp (-c * (t : ℝ)) := by
      dsimp only [F]
      rw [mul_assoc, mul_comm (Real.exp (c * (t : ℝ))), hcancel, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hb t) (Real.exp_pos _).le

/-- The deterministic decay rate is explicitly −L/4; only the envelope
constant depends on the continuous sample path. -/
theorem global_envelope_of_rowEnergy
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (M : ℝ≥0 → Matrix n n ℂ) (hM : Continuous M) (L : ℝ)
    (hpos : ∀ i t, 0 < rowEnergy (M t) i)
    (hlim : ∀ i, Tendsto (fun t : ℝ≥0 => Real.log (rowEnergy (M t) i) / (t : ℝ)) atTop (𝓝 L))
    (hL : L < 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ≥0, ‖M t‖ ≤ C * Real.exp (-(-L/4) * (t : ℝ)) := by
  apply global_envelope_of_eventual_exponential_decay M hM (-L/4)
  have h := eventually_le_exp_of_log_rate (fun t => ‖M t‖) (L/2) (L/4)
    (operatorNorm_log_rate_of_rowEnergy M L hpos hlim) (by linarith)
  simpa only [neg_div, neg_neg] using h

/-- One almost-sure envelope event with a fixed deterministic rate, suitable
for pathwise stochastic-integral convergence arguments. -/
theorem ae_global_envelope_of_rowEnergy
    {n Ω : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [MeasurableSpace Ω] (P : Measure Ω) (M : ℝ≥0 → Ω → Matrix n n ℂ)
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (L : ℝ)
    (hpos : ∀ i, ∀ᵐ ω ∂P, ∀ t, 0 < rowEnergy (M t ω) i)
    (hlim : ∀ i, ∀ᵐ ω ∂P, Tendsto
      (fun t : ℝ≥0 => Real.log (rowEnergy (M t ω) i) / (t : ℝ)) atTop (𝓝 L))
    (hL : L < 0) :
    ∀ᵐ ω ∂P, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ≥0, ‖M t ω‖ ≤ C * Real.exp (-(-L/4) * (t : ℝ)) := by
  filter_upwards [hMc, ae_all_iff.mpr hpos, ae_all_iff.mpr hlim] with ω hc hp hl
  exact global_envelope_of_rowEnergy (fun t => M t ω) hc L hp hl hL

end MatrixBougerol.RowNormDecayEnvelope
