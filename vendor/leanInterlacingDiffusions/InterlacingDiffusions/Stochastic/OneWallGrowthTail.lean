module

public import InterlacingDiffusions.Stochastic.OneWallGrowthGronwall
import Mathlib.Tactic

/-! Exit tails from actual common-prefix L² envelopes. Events are measured by
the underlying measure, so these bounds also apply before a separate event
measurability lemma. No stopping-time or nonexplosion conclusion is assumed. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace InterlacingDiffusions.Stochastic

/-- Markov's inequality for the event of any threshold crossing on a prefix. -/
theorem prefix_exit_probability_le_of_L2_envelope {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (U : Ω → ℝ)
    (hU2 : MemLp U 2 P)
    (hUp : ∀ᵐ ω ∂P, ∀ t ≤ T, ‖X t ω‖ ≤ U ω) (r : ℝ) (hr : 0 < r) :
    P {ω | ∃ t ≤ T, r ≤ ‖X t ω‖} ≤
      ENNReal.ofReal ((∫ ω, (U ω)^2 ∂P) / r^2) := by
  have hsub : {ω | ∃ t ≤ T, r ≤ ‖X t ω‖} ≤ᵐ[P] {ω | r^2 ≤ (U ω)^2} := by
    filter_upwards [hUp] with ω hω
    rintro ⟨t, ht, hrt⟩
    exact pow_le_pow_left₀ hr.le (hrt.trans (hω t ht)) 2
  have hbound := (hU2.integrable_sq.div_const (r^2)).measure_le_integral
    (Eventually.of_forall fun ω => div_nonneg (sq_nonneg (U ω)) (sq_nonneg r))
    (s := {ω | r^2 ≤ (U ω)^2}) (fun ω hω => (le_div_iff₀ (sq_pos_of_pos hr)).mpr (by simpa using hω))
  rw [integral_div] at hbound
  exact (measure_mono_ae hsub).trans hbound

/-- A uniform square-moment constant yields the usual inverse-square exit tail. -/
theorem prefix_exit_probability_le_of_uniform_L2_envelope {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (U : Ω → ℝ)
    (hU2 : MemLp U 2 P)
    (hUp : ∀ᵐ ω ∂P, ∀ t ≤ T, ‖X t ω‖ ≤ U ω)
    (C : ℝ) (hC : (∫ ω, (U ω)^2 ∂P) ≤ C) (r : ℝ) (hr : 0 < r) :
    P {ω | ∃ t ≤ T, r ≤ ‖X t ω‖} ≤ ENNReal.ofReal (C / r^2) :=
  (prefix_exit_probability_le_of_L2_envelope X T U hU2 hUp r hr).trans
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hC (sq_nonneg r)))

/-- Uniform prefix estimates force the probabilities of increasing artificial
wall hits to zero. This is a localization tool; it constructs no limiting path. -/
theorem uniform_prefix_exit_probabilities_tendsto_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (X : ℕ → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (U : ℕ → Ω → ℝ)
    (hU2 : ∀ n, MemLp (U n) 2 P)
    (hUp : ∀ n, ∀ᵐ ω ∂P, ∀ t ≤ T, ‖X n t ω‖ ≤ U n ω)
    (C : ℝ≥0) (hC : ∀ n, (∫ ω, (U n ω)^2 ∂P) ≤ (C : ℝ)) :
    Tendsto (fun n => P {ω | ∃ t ≤ T, ((n + 1 : ℕ) : ℝ) ≤ ‖X n t ω‖})
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal ((C : ℝ) / ((n + 1 : ℕ) : ℝ)))
      atTop (𝓝 0) := by
    have hh := (tendsto_const_div_atTop_nhds_zero_nat (C : ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) (fun n => ?_)
  have hr : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  exact (prefix_exit_probability_le_of_uniform_L2_envelope (X n) T (U n) (hU2 n)
    (hUp n) C (hC n) _ hr).trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_left C.coe_nonneg hr (by
        have hh : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
        nlinarith)))

end InterlacingDiffusions.Stochastic
