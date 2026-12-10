module

public import LaguerreEvolution.Internal.ScalarBrownianConstructionBounds
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic

/-! Stochastic continuity follows from the actual fourth increment moments. -/
@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace LaguerreGeneral.Internal.ScalarBrownianConstruction

/-- Fourth-moment Markov estimate for any two deterministic times. -/
theorem measureReal_large_increment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (s t : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε ≤ ‖B t ω-B s ω‖} ≤ 3*((t : ℝ)-s)^2 / ε^4 := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  apply (le_div_iff₀ (pow_pos hε 4)).mpr
  rw [mul_comm]
  have hsub : {ω | ε ≤ ‖B t ω-B s ω‖} ⊆
      {ω | ε^4 ≤ (B t ω-B s ω)^4} := by
    intro ω hω
    change ε^4 ≤ (B t ω-B s ω)^4
    have hh := pow_le_pow_left₀ hε.le hω 4
    simpa only [Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)] using hh
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by positivity)).trans
    ((mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun ω => by positivity)
      (integrable_increment_fourth hB s t) _).trans_eq (increment_fourth_moment hB s t))

/-- Finite-dimensional Brownian laws alone imply stochastic continuity. -/
theorem tendstoInMeasure_of_tendsto_time {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (u : ℕ → ℝ≥0) (t : ℝ≥0) (hu : Tendsto u atTop (𝓝 t)) :
    TendstoInMeasure P (fun n => B (u n)) atTop (B t) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  apply squeeze_zero (fun n => measureReal_nonneg) (fun n => measureReal_large_increment hB t (u n) hε)
  have hreal : Tendsto (fun n => (u n : ℝ)) atTop (𝓝 (t : ℝ)) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp hu
  simpa using ((tendsto_const_nhds.mul ((hreal.sub_const (t : ℝ)).pow 2)).div_const (ε^4) :
    Tendsto (fun n => 3*((u n : ℝ)-t)^2 / ε^4) atTop (𝓝 (3*((t : ℝ)-t)^2 / ε^4)))

end LaguerreGeneral.Internal.ScalarBrownianConstruction
