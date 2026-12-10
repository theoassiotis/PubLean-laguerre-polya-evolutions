module

public import HuaPickrell.ScalarGaugeWiener
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! Gaussian bridge weights for a scalar diffusion with additive noise `√2`.
The construction uses one continuous Wiener law at unit horizon. The bridge
from x to y in time t is evaluated at fraction u of the time, so its centered
fluctuation is `√(2t) * (B(u) - u B(1))`. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set ContinuousMap
open scoped NNReal Topology Interval

namespace HuaPickrell.ScalarGauge

/-- The bridge from x to y at unit time fraction u for variance profile 2t. -/
def bridgePoint (t : Time) (x y : ℝ) (w : WienerPath) (u : ℝ) : ℝ :=
  (1 - u) * x + u * y + Real.sqrt (2 * (t : ℝ)) * (w u.toNNReal - u * w 1)

/-- The path integral of the potential over the bridge, in unit-time coordinates. -/
def bridgeEnergy (V : ℝ → ℝ) (t : Time) (x y : ℝ) (w : WienerPath) : ℝ :=
  ∫ u in (0 : ℝ)..1, V (bridgePoint t x y w u)

def bridgeWeight (V : ℝ → ℝ) (t : Time) (x y : ℝ) (w : WienerPath) : ℝ :=
  Real.exp (-(t : ℝ) * bridgeEnergy V t x y w)

/-- The Feynman–Kac factor of the explicit Gaussian bridge. -/
def bridgeExpectation (V : ℝ → ℝ) (t : Time) (x y : ℝ) : ℝ :=
  ∫ w, bridgeWeight V t x y w ∂wienerMeasure

theorem continuous_bridgePoint_timeFraction (t : Time) (x y : ℝ) (w : WienerPath) :
    Continuous (bridgePoint t x y w) := by
  have hw := w.continuous.comp continuous_real_toNNReal
  unfold bridgePoint
  fun_prop

theorem continuous_bridgePoint_params (t : Time) (u : ℝ) :
    Continuous (fun p : (ℝ × ℝ) × WienerPath => bridgePoint t p.1.1 p.1.2 p.2 u) := by
  have h₁ : Continuous (fun p : (ℝ × ℝ) × WienerPath => p.2 u.toNNReal) :=
    (continuous_eval_const u.toNNReal).comp continuous_snd
  have h₂ : Continuous (fun p : (ℝ × ℝ) × WienerPath => p.2 1) :=
    (continuous_eval_const 1).comp continuous_snd
  unfold bridgePoint
  fun_prop

theorem continuous_bridgeEnergy (V : ℝ → ℝ) (hV : Continuous V)
    {C : ℝ} (hC : ∀ x, |V x| ≤ C) (t : Time) :
    Continuous (fun p : (ℝ × ℝ) × WienerPath => bridgeEnergy V t p.1.1 p.1.2 p.2) := by
  apply intervalIntegral.continuous_of_dominated_interval (bound := fun _ => C)
  · intro p
    exact (hV.comp (continuous_bridgePoint_timeFraction t p.1.1 p.1.2 p.2)).aestronglyMeasurable
  · exact fun p => Eventually.of_forall fun r _ => by
      simpa only [Real.norm_eq_abs] using hC (bridgePoint t p.1.1 p.1.2 p.2 r)
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun u _ => hV.comp (continuous_bridgePoint_params t u)

theorem continuous_bridgeWeight (V : ℝ → ℝ) (hV : Continuous V)
    {C : ℝ} (hC : ∀ x, |V x| ≤ C) (t : Time) :
    Continuous (fun p : (ℝ × ℝ) × WienerPath => bridgeWeight V t p.1.1 p.1.2 p.2) :=
  Real.continuous_exp.comp ((continuous_bridgeEnergy V hV hC t).const_mul (-(t : ℝ)))

theorem abs_bridgeEnergy_le (V : ℝ → ℝ) {C : ℝ} (hC : ∀ x, |V x| ≤ C)
    (t : Time) (x y : ℝ) (w : WienerPath) :
    |bridgeEnergy V t x y w| ≤ C := by
  simpa [bridgeEnergy, Real.norm_eq_abs] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun u => V (bridgePoint t x y w u))
      fun u _ => by simpa only [Real.norm_eq_abs] using hC (bridgePoint t x y w u))

theorem bridgeWeight_bounds (V : ℝ → ℝ) {C : ℝ} (hC : ∀ x, |V x| ≤ C)
    (t : Time) (x y : ℝ) (w : WienerPath) :
    Real.exp (-(t : ℝ) * C) ≤ bridgeWeight V t x y w ∧
      bridgeWeight V t x y w ≤ Real.exp ((t : ℝ) * C) := by
  have he := abs_le.mp (abs_bridgeEnergy_le V hC t x y w)
  unfold bridgeWeight
  constructor
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left he.2 (neg_nonpos.mpr t.coe_nonneg))
  · apply Real.exp_le_exp.mpr
    simpa only [neg_mul_neg] using mul_le_mul_of_nonpos_left he.1 (neg_nonpos.mpr t.coe_nonneg)

theorem integrable_bridgeWeight (V : ℝ → ℝ) (hV : Continuous V)
    {C : ℝ} (hC : ∀ x, |V x| ≤ C) (t : Time) (x y : ℝ) :
    Integrable (bridgeWeight V t x y) wienerMeasure := by
  have hm : Continuous (bridgeWeight V t x y) :=
    (continuous_bridgeWeight V hV hC t).comp
      (continuous_const.prodMk continuous_id : Continuous fun w : WienerPath => ((x, y), w))
  refine (integrable_const (Real.exp ((t : ℝ) * C))).mono' hm.aestronglyMeasurable ?_
  exact Eventually.of_forall fun w => by
    have hpos : 0 ≤ bridgeWeight V t x y w := Real.exp_nonneg _
    rw [Real.norm_of_nonneg hpos]
    exact (bridgeWeight_bounds V hC t x y w).2

theorem bridgeExpectation_bounds (V : ℝ → ℝ) (hV : Continuous V)
    {C : ℝ} (hC : ∀ x, |V x| ≤ C) (t : Time) (x y : ℝ) :
    Real.exp (-(t : ℝ) * C) ≤ bridgeExpectation V t x y ∧
      bridgeExpectation V t x y ≤ Real.exp ((t : ℝ) * C) := by
  have hi := integrable_bridgeWeight V hV hC t x y
  constructor
  · simpa [bridgeExpectation] using
      integral_mono (integrable_const (Real.exp (-(t : ℝ) * C))) hi
        (fun w => (bridgeWeight_bounds V hC t x y w).1)
  · simpa [bridgeExpectation] using
      integral_mono hi (integrable_const (Real.exp ((t : ℝ) * C)))
        (fun w => (bridgeWeight_bounds V hC t x y w).2)

theorem continuous_bridgeExpectation (V : ℝ → ℝ) (hV : Continuous V)
    {C : ℝ} (hC : ∀ x, |V x| ≤ C) (t : Time) :
    Continuous (fun z : ℝ × ℝ => bridgeExpectation V t z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply continuousAt_of_dominated (bound := fun _ => Real.exp ((t : ℝ) * C))
  · exact Eventually.of_forall fun p => (integrable_bridgeWeight V hV hC t p.1 p.2).aestronglyMeasurable
  · exact Eventually.of_forall fun p => Eventually.of_forall fun w => by
      have hpos : 0 ≤ bridgeWeight V t p.1 p.2 w := Real.exp_nonneg _
      rw [Real.norm_of_nonneg hpos]
      exact (bridgeWeight_bounds V hC t p.1 p.2 w).2
  · exact integrable_const _
  · exact Eventually.of_forall fun w =>
      ((continuous_bridgeWeight V hV hC t).comp (continuous_id.prodMk continuous_const)).continuousAt

theorem bridgeExpectation_add_const (V : ℝ → ℝ) (hV : Continuous V)
    (b : ℝ) (t : Time) (x y : ℝ) :
    bridgeExpectation (fun z => V z + b) t x y =
      Real.exp (-b * (t : ℝ)) * bridgeExpectation V t x y := by
  have hVw (w : WienerPath) :
      bridgeEnergy (fun z => V z + b) t x y w = bridgeEnergy V t x y w + b := by
    unfold bridgeEnergy
    have hi : IntervalIntegrable (fun u => V (bridgePoint t x y w u)) volume 0 1 :=
      (hV.comp (continuous_bridgePoint_timeFraction t x y w)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => b) volume 0 1)]
    simp
  have hW (w : WienerPath) :
      bridgeWeight (fun z => V z + b) t x y w = Real.exp (-b * (t : ℝ)) * bridgeWeight V t x y w := by
    unfold bridgeWeight
    rw [hVw, show -(t : ℝ) * (bridgeEnergy V t x y w + b) =
      -b * (t : ℝ) + -(t : ℝ) * bridgeEnergy V t x y w by ring, Real.exp_add]
  simp only [bridgeExpectation, hW, integral_const_mul]

private theorem bridgePoint_reversal (t : Time) (x y : ℝ) (w v : WienerPath)
    (h₀ : w 0 = 0) (hR : ∀ r ≤ (1 : Time), v r = w (1 - r) - w 1)
    (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    bridgePoint t x y v u = bridgePoint t y x w (1 - u) := by
  have hU : u.toNNReal ≤ (1 : Time) := by
    exact Real.toNNReal_le_iff_le_coe.mpr (by simpa only [NNReal.coe_one] using hu.2)
  have hRev : (1 : Time) - u.toNNReal = (1 - u).toNNReal := by
    apply NNReal.eq
    simp only [NNReal.coe_sub hU, NNReal.coe_one, Real.coe_toNNReal _ hu.1,
      Real.coe_toNNReal _ (sub_nonneg.mpr hu.2)]
  have hT : v 1 = -w 1 := by simpa [h₀] using hR 1 le_rfl
  simp only [bridgePoint, hR _ hU, hT, hRev]
  ring

/-- The bridge expectation is symmetric under interchange of its endpoints. -/
theorem bridgeExpectation_symm (V : ℝ → ℝ) (hV : Continuous V)
    {C : ℝ} (hC : ∀ x, |V x| ≤ C) (t : Time) (x y : ℝ) :
    bridgeExpectation V t x y = bridgeExpectation V t y x := by
  obtain ⟨R, hR, he⟩ := exists_wiener_reversal 1
  unfold bridgeExpectation
  calc
    _ = ∫ w, bridgeWeight V t x y w ∂(wienerMeasure.map R) := by rw [hR.map_eq]
    _ = ∫ w, bridgeWeight V t x y (R w) ∂wienerMeasure := by
      have hm : Continuous (bridgeWeight V t x y) :=
        (continuous_bridgeWeight V hV hC t).comp
          (continuous_const.prodMk continuous_id : Continuous fun w : WienerPath => ((x, y), w))
      exact integral_map hR.measurable.aemeasurable hm.aestronglyMeasurable
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [he, wiener_eval_zero] with w hw h₀
      have hE : bridgeEnergy V t x y (R w) = bridgeEnergy V t y x w := by
        unfold bridgeEnergy
        calc
          _ = ∫ u in (0 : ℝ)..1, V (bridgePoint t y x w (1 - u)) := by
            apply intervalIntegral.integral_congr
            intro u hu
            apply congrArg V
            exact bridgePoint_reversal t x y w (R w) h₀ hw u
              (by simpa only [uIcc_of_le zero_le_one] using hu)
          _ = _ := by
            simpa only [sub_self, sub_zero] using
              (intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
                (fun u => V (bridgePoint t y x w u)) 1)
      unfold bridgeWeight
      rw [hE]

end HuaPickrell.ScalarGauge
