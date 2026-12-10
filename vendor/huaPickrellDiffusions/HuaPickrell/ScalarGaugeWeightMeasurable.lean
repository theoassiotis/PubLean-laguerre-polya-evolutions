module

public import HuaPickrell.ScalarGaugeDisintegration

/-! Measurability of the Wiener gauge prior to identifying the scalar law. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory Topology

namespace HuaPickrell.ScalarGauge

private theorem measurable_freeWeight (V : ℝ → ℝ) (hV : Continuous V)
    {C : ℝ} (hC : ∀ x, |V x| ≤ C) (T : Time) (x : ℝ) :
    Measurable (freeWeight V T x) := by
  let E := freeEndpoint T x
  have hWF : Continuous (fun p : ℝ × WienerPath => bridgeWeight V T x p.1 p.2) :=
    (continuous_bridgeWeight V hV hC T).comp
      ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  have h : Measurable (fun w => bridgeWeight V T x (E w) (centeredPath w)) :=
    hWF.measurable.comp ((measurable_freeEndpoint T x).prodMk measurable_centeredPath)
  have he : freeWeight V T x = (fun w => bridgeWeight V T x (E w) (centeredPath w)) :=
    funext (freeWeight_eq_bridgeWeight V T x)
  rw [he]
  exact h

/-- The positive free-path gauge weight is Borel on the continuous-path space. -/
theorem freeGaugeWeight_measurable (c d : ℝ) (T : Time) (x : ℝ) :
    Measurable (freeGaugeWeight c d T x) := by
  have h : Measurable (freeWeight (potential c d) T x) :=
    measurable_freeWeight (potential c d) (continuous_potential c d) (abs_potential_le c d) T x
  have he : Measurable (fun w => Real.exp (primitive c d (freeEndpoint T x w) - primitive c d x)) :=
    Real.continuous_exp.measurable.comp
      (((continuous_primitive c d).measurable.comp (measurable_freeEndpoint T x)).sub
        measurable_const)
  exact he.mul h

theorem freeGaugeWeight_pos (c d : ℝ) (T : Time) (x : ℝ) (w : WienerPath) :
    0 < freeGaugeWeight c d T x w :=
  mul_pos (Real.exp_pos _) (Real.exp_pos _)

end HuaPickrell.ScalarGauge
