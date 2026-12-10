module

public import HuaPickrell.ScalarGauge
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

/-! Disintegrating the actual Wiener potential weight at its terminal
coordinate. Joint Gaussianity and vanishing cross-covariance separate the
entire centered bridge path from the terminal Gaussian variable. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set ContinuousMap
open scoped NNReal ENNReal ProbabilityTheory Topology Interval

namespace HuaPickrell.ScalarGauge

/-- The centered unit-time bridge, extended by zero through later times. -/
def centeredPath (w : WienerPath) : WienerPath where
  toFun u := w (min u 1) - (min u (1 : Time) : ℝ) * w 1
  continuous_toFun :=
    (w.continuous.comp (continuous_id.min continuous_const)).sub
      ((NNReal.continuous_coe.comp (continuous_id.min continuous_const)).mul continuous_const)

@[simp] theorem centeredPath_one (w : WienerPath) : centeredPath w 1 = 0 := by
  simp [centeredPath]

theorem measurable_centeredPath : Measurable centeredPath := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  exact (measurable_pathEval (min u 1)).sub ((measurable_pathEval 1).const_mul (min u (1 : Time) : ℝ))

private theorem centeredPath_jointGaussian_terminal :
    IsGaussianProcess (Sum.elim (fun t w => centeredPath w t) (fun (_ : Unit) => pathEval 1))
      wienerMeasure := by
  apply wienerMeasure_isBrownianReal.toIsPreBrownianReal.isGaussianProcess.of_isGaussianProcess
  intro i
  classical
  cases i with
  | inl u =>
      let r := min u (1 : Time)
      refine ⟨{r, 1},
        { toFun := fun z => z ⟨r, by simp⟩ - (r : ℝ) * z ⟨1, by simp⟩
          map_add' := by intro x y; simp; ring
          map_smul' := by intro c x; simp; ring }, ?_⟩
      intro w
      rfl
  | inr i =>
      refine ⟨{1}, ContinuousLinearMap.proj ⟨1, by simp⟩, ?_⟩
      intro w
      rfl

/-- The whole continuous centered bridge is independent of the terminal
standard Gaussian. -/
theorem centeredPath_indep_terminal : IndepFun centeredPath (pathEval 1) wienerMeasure := by
  have hFun : IndepFun (fun w u => centeredPath w u) (fun w (_ : Unit) => pathEval 1 w)
      wienerMeasure := by
    apply centeredPath_jointGaussian_terminal.indepFun_of_covariance_eq_zero
    · exact fun u => ((measurable_pathEval u).comp measurable_centeredPath).aemeasurable
    · exact fun _ => (measurable_pathEval 1).aemeasurable
    · intro u i
      let r := min u (1 : Time)
      have hr : r ≤ (1 : Time) := min_le_right _ _
      change cov[fun w : WienerPath => w r - (r : ℝ) * w 1,
        fun w => w 1; wienerMeasure] = 0
      have h := MatrixBougerol.ExtendedBrownianReversal.covariance_linear_combination
        wienerMeasure_isBrownianReal.toIsPreBrownianReal 1 r 1 (r : ℝ) 0
      simpa only [zero_mul, sub_zero, mul_zero, add_zero, min_eq_left hr, min_self, NNReal.coe_one,
        mul_one, sub_self, pathEval] using h
  have hRaw : IndepFun (fun w u => centeredPath w u) (pathEval 1) wienerMeasure :=
    hFun.comp measurable_id (measurable_pi_apply ())
  have hm : (inferInstance : MeasurableSpace WienerPath).comap centeredPath =
      MeasurableSpace.comap (fun w u => centeredPath w u) inferInstance := by
    calc
      _ = (MeasurableSpace.comap (fun w : WienerPath => fun t : Time => w t)
        inferInstance).comap centeredPath :=
        congrArg (MeasurableSpace.comap centeredPath) path_measurableSpace_eq_comap
      _ = _ := by rw [MeasurableSpace.comap_comp]; rfl
  change Indep ((inferInstance : MeasurableSpace WienerPath).comap centeredPath)
    ((inferInstance : MeasurableSpace ℝ).comap (pathEval 1)) wienerMeasure
  rw [hm]
  exact hRaw

/-- The unconditioned endpoint at unit time fraction one. -/
def freeEndpoint (t : Time) (x : ℝ) (w : WienerPath) : ℝ :=
  x + Real.sqrt (2 * (t : ℝ)) * w 1

theorem measurable_freeEndpoint (t : Time) (x : ℝ) : Measurable (freeEndpoint t x) :=
  ((measurable_pathEval 1).const_mul _).const_add _

theorem freeEndpoint_hasLaw (t : Time) (x : ℝ) :
    HasLaw (freeEndpoint t x) (gaussianReal x (2 * t)) wienerMeasure := by
  have h := gaussianReal_const_add (gaussianReal_const_mul
    (wienerMeasure_isBrownianReal.hasLaw_eval 1) (Real.sqrt (2 * (t : ℝ)))) x
  let v : ℝ≥0 := ⟨Real.sqrt (2 * (t : ℝ)) ^ 2, sq_nonneg _⟩
  have hv : v * (1 : ℝ≥0) = 2 * t := by
    apply NNReal.eq
    rw [mul_one, NNReal.coe_mul, NNReal.coe_ofNat]
    exact Real.sq_sqrt (by positivity)
  change HasLaw (freeEndpoint t x)
    (gaussianReal (Real.sqrt (2 * (t : ℝ)) * 0 + x) (v * 1)) wienerMeasure at h
  simpa only [hv, mul_zero, zero_add] using h

theorem freeEndpoint_indep_centeredPath (t : Time) (x : ℝ) :
    IndepFun (freeEndpoint t x) centeredPath wienerMeasure :=
  (centeredPath_indep_terminal.comp measurable_id
    (by fun_prop : Measurable fun a : ℝ => x + Real.sqrt (2 * (t : ℝ)) * a)).symm

/-- The unconditioned Wiener path at a fraction of the physical time. -/
def freePoint (t : Time) (x : ℝ) (w : WienerPath) (u : ℝ) : ℝ :=
  x + Real.sqrt (2 * (t : ℝ)) * w u.toNNReal

def freeWeight (V : ℝ → ℝ) (t : Time) (x : ℝ) (w : WienerPath) : ℝ :=
  Real.exp (-(t : ℝ) * ∫ u in (0 : ℝ)..1, V (freePoint t x w u))

private theorem bridgePoint_centeredPath (t : Time) (x y : ℝ) (w : WienerPath)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    bridgePoint t x y (centeredPath w) u = bridgePoint t x y w u := by
  have hU : u.toNNReal ≤ (1 : Time) :=
    Real.toNNReal_le_iff_le_coe.mpr (by simpa only [NNReal.coe_one] using hu.2)
  unfold bridgePoint
  rw [centeredPath_one]
  simp only [centeredPath, ContinuousMap.coe_mk, min_eq_left hU, Real.coe_toNNReal u hu.1,
    mul_zero, sub_zero, NNReal.coe_one, min_eq_left hu.2]

private theorem bridgeWeight_centeredPath (V : ℝ → ℝ) (t : Time)
    (x y : ℝ) (w : WienerPath) :
    bridgeWeight V t x y (centeredPath w) = bridgeWeight V t x y w := by
  have he : bridgeEnergy V t x y (centeredPath w) = bridgeEnergy V t x y w := by
    unfold bridgeEnergy
    apply intervalIntegral.integral_congr
    intro u hu
    exact congrArg V (bridgePoint_centeredPath t x y w
      (by simpa only [uIcc_of_le zero_le_one] using hu))
  unfold bridgeWeight
  rw [he]

private theorem bridgePoint_terminal (t : Time) (x : ℝ) (w : WienerPath) (u : ℝ) :
    bridgePoint t x (freeEndpoint t x w) w u = freePoint t x w u := by
  unfold bridgePoint freeEndpoint freePoint
  ring

theorem freeWeight_eq_bridgeWeight (V : ℝ → ℝ) (t : Time) (x : ℝ) (w : WienerPath) :
    freeWeight V t x w = bridgeWeight V t x (freeEndpoint t x w) (centeredPath w) := by
  rw [bridgeWeight_centeredPath]
  unfold freeWeight bridgeWeight bridgeEnergy
  simp only [bridgePoint_terminal]

/-- Exact weighted endpoint formula for the free Wiener path. The bridge
expectation and the Gaussian factor are those of the same construction. -/
theorem freeWeight_lintegral_eq_bridge (V : ℝ → ℝ) (hV : Continuous V)
    {C : ℝ} (hC : ∀ x, |V x| ≤ C) (t : Time) (ht : 0 < t) (x : ℝ)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ w, ENNReal.ofReal (freeWeight V t x w) * f (freeEndpoint t x w) ∂wienerMeasure) =
      ∫⁻ y, ENNReal.ofReal (heatDensity t x y * bridgeExpectation V t x y) * f y := by
  let E := freeEndpoint t x
  let F := fun p : ℝ × WienerPath => ENNReal.ofReal (bridgeWeight V t x p.1 p.2) * f p.1
  have hWF : Continuous (fun p : ℝ × WienerPath => bridgeWeight V t x p.1 p.2) :=
    (continuous_bridgeWeight V hV hC t).comp
      ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  have hF : Measurable F := hWF.measurable.ennreal_ofReal.mul (hf.comp measurable_fst)
  have hE : Measurable E := measurable_freeEndpoint t x
  have hMap : wienerMeasure.map (fun w => (E w, centeredPath w)) =
      (gaussianReal x (2 * t)).prod (wienerMeasure.map centeredPath) := by
    rw [← (freeEndpoint_hasLaw t x).map_eq]
    exact (indepFun_iff_map_prod_eq_prod_map_map hE.aemeasurable
      measurable_centeredPath.aemeasurable).mp (freeEndpoint_indep_centeredPath t x)
  have hBridge (y : ℝ) : Measurable (fun w => ENNReal.ofReal (bridgeWeight V t x y w)) :=
    (hWF.comp (continuous_const.prodMk continuous_id :
      Continuous fun w : WienerPath => (y, w))).measurable.ennreal_ofReal
  have hG : Measurable (fun y => ENNReal.ofReal (bridgeExpectation V t x y) * f y) :=
    ((continuous_bridgeExpectation V hV hC t).comp
      (continuous_const.prodMk continuous_id : Continuous fun y : ℝ => (x, y))).measurable.ennreal_ofReal.mul hf
  calc
    _ = ∫⁻ w, F (E w, centeredPath w) ∂wienerMeasure := by
      apply lintegral_congr
      intro w
      rw [freeWeight_eq_bridgeWeight]
    _ = ∫⁻ p, F p ∂(wienerMeasure.map (fun w => (E w, centeredPath w))) :=
      (lintegral_map hF (hE.prodMk measurable_centeredPath)).symm
    _ = ∫⁻ y, ∫⁻ w, F (y, w) ∂(wienerMeasure.map centeredPath)
          ∂(gaussianReal x (2 * t)) := by
      rw [hMap, lintegral_prod _ hF.aemeasurable]
    _ = ∫⁻ y, ENNReal.ofReal (bridgeExpectation V t x y) * f y ∂(gaussianReal x (2 * t)) := by
      apply lintegral_congr
      intro y
      have hMeas : Measurable (fun w : WienerPath => F (y, w)) :=
        hF.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_map hMeas measurable_centeredPath]
      change (∫⁻ w, ENNReal.ofReal (bridgeWeight V t x y (centeredPath w)) * f y
        ∂wienerMeasure) = _
      simp_rw [bridgeWeight_centeredPath]
      rw [lintegral_mul_const (f y) (hBridge y)]
      rw [bridgeExpectation, ofReal_integral_eq_lintegral_ofReal
        (integrable_bridgeWeight V hV hC t x y) (Eventually.of_forall fun _ => Real.exp_nonneg _)]
    _ = _ := by
      rw [gaussianReal_of_var_ne_zero x (mul_pos (by norm_num) ht).ne',
        lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hG]
      apply lintegral_congr
      intro y
      change ENNReal.ofReal (heatDensity t x y) *
        (ENNReal.ofReal (bridgeExpectation V t x y) * f y) = _
      rw [← mul_assoc, ← ENNReal.ofReal_mul (heatDensity_pos ht x y).le]

/-- The raw Wiener weight after the endpoint half-primitive factor. -/
def freeGaugeWeight (c d : ℝ) (t : Time) (x : ℝ) (w : WienerPath) : ℝ :=
  Real.exp (primitive c d (freeEndpoint t x w) - primitive c d x) *
    freeWeight (potential c d) t x w

theorem freeGauge_lintegral_eq_additiveDensity (c d : ℝ) (t : Time) (ht : 0 < t) (x : ℝ)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ w, ENNReal.ofReal (freeGaugeWeight c d t x w) * f (freeEndpoint t x w) ∂wienerMeasure) =
      ∫⁻ y, ENNReal.ofReal (additiveDensity c d t x y) * f y := by
  let F := fun y => ENNReal.ofReal (Real.exp (primitive c d y - primitive c d x)) * f y
  have hF : Measurable F :=
    (Real.continuous_exp.comp ((continuous_primitive c d).sub continuous_const)).measurable.ennreal_ofReal.mul hf
  convert freeWeight_lintegral_eq_bridge (potential c d) (continuous_potential c d)
    (abs_potential_le c d) t ht x F hF using 1
  · apply lintegral_congr
    intro w
    unfold freeGaugeWeight F
    rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
    ring
  · apply lintegral_congr
    intro y
    unfold additiveDensity F
    rw [ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) (heatDensity_pos ht x y).le),
      ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_mul (heatDensity_pos ht x y).le]
    ring

/-- The Wiener gauge endpoint has the declared Lebesgue density in the
Lamperti coordinate. -/
theorem freeGauge_map_eq_additiveDensity (c d : ℝ) (t : Time) (ht : 0 < t) (x : ℝ) :
    (wienerMeasure.withDensity (fun w => ENNReal.ofReal (freeGaugeWeight c d t x w))).map
        (freeEndpoint t x) =
      volume.withDensity (fun y => ENNReal.ofReal (additiveDensity c d t x y)) := by
  ext S hS
  have hm := measurable_freeEndpoint t x
  rw [Measure.map_apply hm hS, withDensity_apply _ (hm hS), withDensity_apply _ hS,
    ← lintegral_indicator (hm hS), ← lintegral_indicator hS]
  let f := S.indicator (fun _ : ℝ => (1 : ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hS
  convert freeGauge_lintegral_eq_additiveDensity c d t ht x f hf using 1
  · apply lintegral_congr
    intro w
    by_cases hw : freeEndpoint t x w ∈ S <;> simp [f, hw]
  · apply lintegral_congr
    intro y
    by_cases hy : y ∈ S <;> simp [f, hy]

end HuaPickrell.ScalarGauge
