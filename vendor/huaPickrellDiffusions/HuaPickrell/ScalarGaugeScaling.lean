module

public import HuaPickrell.ScalarGaugeDisintegration
public import HuaPickrell.ScalarReversal
import Mathlib.Tactic

/-! Relating physical time to the unit-horizon Wiener bridge. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ProbabilityTheory

namespace HuaPickrell.ScalarGauge

/-- The standard Wiener coordinate rescaled to a physical horizon. -/
noncomputable def scaledWiener (T : Time) (s : Time) (w : WienerPath) : ℝ :=
  Real.sqrt (T : ℝ) * pathEval (s / T) w

theorem measurable_scaledWiener (T s : Time) : Measurable (scaledWiener T s) :=
  (measurable_pathEval (s / T)).const_mul _

theorem scaledWiener_isBrownianReal (T : Time) (hT : 0 < T) :
    IsBrownianReal (scaledWiener T) wienerMeasure := by
  let hB := wienerMeasure_isBrownianReal.toIsPreBrownianReal
  have hb : IsPreBrownianReal (scaledWiener T) wienerMeasure := by
    refine IsGaussianProcess.isPreBrownianReal_of_covariance ?_ (fun u => ?_) (fun u v huv => ?_)
    · exact (IsGaussianProcess.comp_right hB.isGaussianProcess (fun u : Time => u / T)).smul _
    · unfold scaledWiener
      rw [integral_const_mul, hB.integral_eval, mul_zero]
    · unfold scaledWiener
      rw [covariance_const_mul_left, covariance_const_mul_right, hB.covariance_eval,
        min_eq_left (div_le_div_of_nonneg_right huv T.coe_nonneg),
        NNReal.coe_div, ← mul_assoc, ← pow_two, Real.sq_sqrt T.coe_nonneg]
      field_simp [(show 0 < (T : ℝ) from hT).ne']
  refine ⟨hb, ?_⟩
  exact Filter.Eventually.of_forall fun w =>
    continuous_const.mul (w.continuous.comp (continuous_id.div_const T))

noncomputable def scaledWienerBasis (T : Time) (hT : 0 < T) :
    BrownianBasis 1 WienerPath wienerMeasure :=
  ScalarReversal.naturalScalarBasis (scaledWiener_isBrownianReal T hT) (measurable_scaledWiener T)

theorem sqrt_scaledWiener_eq_freePoint (T : Time) (x : ℝ) (w : WienerPath) (u : ℝ) (hu : 0 ≤ u) :
    x + Real.sqrt 2 * scaledWiener T u.toNNReal w =
      freePoint T x w (u / (T : ℝ)) := by
  have he : (u / (T : ℝ)).toNNReal = u.toNNReal / T := by
    rw [Real.toNNReal_div hu, Real.toNNReal_coe]
  rw [scaledWiener, freePoint, he, ← mul_assoc,
    ← Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
  rfl

theorem sqrt_scaledWiener_eq_freeEndpoint (T : Time) (hT : 0 < T) (x : ℝ) (w : WienerPath) :
    x + Real.sqrt 2 * scaledWiener T T w = freeEndpoint T x w := by
  rw [scaledWiener, freeEndpoint, div_self hT.ne', ← mul_assoc,
    ← Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
  rfl

theorem integral_scaledWiener_eq_unit (V : ℝ → ℝ) (T : Time) (hT : 0 < T)
    (x : ℝ) (w : WienerPath) :
    (∫ s in Set.Ioc (0 : ℝ) (T : ℝ), V (x + Real.sqrt 2 * scaledWiener T s.toNNReal w)) =
      (T : ℝ) * ∫ u in (0 : ℝ)..1, V (freePoint T x w u) := by
  have h0 : (T : ℝ) ≠ 0 := (show (0 : ℝ) < T from hT).ne'
  rw [← intervalIntegral.integral_of_le T.coe_nonneg]
  calc
    _ = ∫ u in (0 : ℝ)..(T : ℝ), V (freePoint T x w (u / (T : ℝ))) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le T.coe_nonneg] at hu
      exact congrArg V (sqrt_scaledWiener_eq_freePoint T x w u hu.1)
    _ = _ := by
      simpa only [zero_div, div_self h0, smul_eq_mul] using
        (intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := (T : ℝ))
          (fun u => V (freePoint T x w u)) h0)

end HuaPickrell.ScalarGauge
