import ISDE.Intertwiners.StoppedPathMarkov
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! Small-time second moments at a finite stopping time, expressed by the
semigroup's norm differences on an observable and its square. -/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory ZeroAtInfty

namespace ISDE

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  [MetrizableSpace E] [SecondCountableTopology E]
variable {P : MarkovSemigroup E} {μ : ProbabilityMeasure (Path E)} {τ : Path E → Time}

/-- The stopped increment of a norm-one C₀ test is small in second mean
when the semigroup is close to the identity on the test and its square. -/
theorem StrongMarkovLaw.integral_sq_stopped_increment_le (h : StrongMarkovLaw P μ) (F : IsFeller P)
    (hτ : IsStoppingTime pathFiltration (fun p => (τ p : WithTop Time)))
    (t : Time) (f : C₀(E, ℝ)) (hf : ‖f‖ ≤ 1) :
    (∫ p, (f (p (τ p+t)) - f (p (τ p)))^2 ∂μ.toMeasure) ≤
      ‖F.operator t (f*f) - f*f‖ + 2 * ‖F.operator t f - f‖ := by
  let x (p : Path E) := p (τ p)
  let y (p : Path E) := p (τ p+t)
  let X (p : Path E) := f (x p)
  let Y (p : Path E) := f (y p)
  let g := f*f
  let Z (p : Path E) := F.operator t f (x p)
  let W (p : Path E) := F.operator t g (x p)
  have hx : Measurable x := (measurable_stopped_pathEvaluation hτ).mono hτ.measurableSpace_le le_rfl
  have hy : Measurable y := by
    let ht := pathStoppingTime_add hτ t
    exact (measurable_stopped_pathEvaluation ht).mono ht.measurableSpace_le le_rfl
  have hg : ‖g‖ ≤ 1 := (norm_mul_le f f).trans (by
    simpa only [one_mul] using mul_le_mul hf hf (norm_nonneg f) zero_le_one)
  have hXi : StronglyMeasurable[hτ.measurableSpace] X :=
    (f.continuous.measurable.comp (measurable_stopped_pathEvaluation hτ)).stronglyMeasurable
  have hBound (v : C₀(E, ℝ)) (r : Path E → E) (hr : Measurable r) (hv : ‖v‖ ≤ 1) :
      Measurable (fun p => v (r p)) ∧ ∀ p, ‖v (r p)‖ ≤ 1 :=
    ⟨v.continuous.measurable.comp hr, fun p => (v.toBCF.norm_coe_le_norm (r p)).trans hv⟩
  have hX := hBound f x hx hf
  have hY := hBound f y hy hf
  have hZ := hBound (F.operator t f) x hx ((F.norm_operator_apply_le t f).trans hf)
  have hW := hBound (F.operator t g) x hx ((F.norm_operator_apply_le t g).trans hg)
  have hprod {a b : Path E → ℝ}
      (ha : Measurable a ∧ ∀ p, ‖a p‖ ≤ 1) (hb : Measurable b ∧ ∀ p, ‖b p‖ ≤ 1) :
      Integrable (a*b) μ.toMeasure := by
    refine Integrable.of_bound (ha.1.mul hb.1).aestronglyMeasurable 1 (Eventually.of_forall fun p => ?_)
    change ‖a p * b p‖ ≤ 1
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul (ha.2 p) (hb.2 p) (norm_nonneg _) zero_le_one
  have hYY : Integrable (Y*Y) μ.toMeasure := hprod hY hY
  have hXX : Integrable (X*X) μ.toMeasure := hprod hX hX
  have hXY : Integrable (X*Y) μ.toMeasure := hprod hX hY
  have hXZ : Integrable (X*Z) μ.toMeasure := hprod hX hZ
  have hXY₂ : Integrable (fun p => 2*(X*Y) p) μ.toMeasure := hXY.const_mul 2
  have hXZ₂ : Integrable (fun p => 2*(X*Z) p) μ.toMeasure := hXZ.const_mul 2
  have hWi : Integrable W μ.toMeasure :=
    Integrable.of_bound hW.1.aestronglyMeasurable 1 (Eventually.of_forall hW.2)
  have hYi : Integrable Y μ.toMeasure :=
    Integrable.of_bound hY.1.aestronglyMeasurable 1 (Eventually.of_forall hY.2)
  have hYYe : ∫ p, (Y*Y) p ∂μ.toMeasure = ∫ p, W p ∂μ.toMeasure := by
    rw [← integral_condExp hτ.measurableSpace_le]
    exact integral_congr_ae (h.condExp_stopped F hτ t g hg)
  have hXYe : ∫ p, (X*Y) p ∂μ.toMeasure = ∫ p, (X*Z) p ∂μ.toMeasure := by
    rw [← integral_condExp hτ.measurableSpace_le]
    apply integral_congr_ae
    refine (condExp_mul_of_stronglyMeasurable_left hXi hXY hYi).trans ?_
    filter_upwards [h.condExp_stopped F hτ t f hf] with p hp
    change X p * μ.toMeasure[Y | hτ.measurableSpace] p = _
    rw [show μ.toMeasure[Y | hτ.measurableSpace] p = Z p from hp]
    rfl
  have he : (∫ p, (Y p - X p)^2 ∂μ.toMeasure) =
      ∫ p, W p - 2 * (X*Z) p + (X*X) p ∂μ.toMeasure := by
    calc
      _ = ∫ p, (Y*Y) p - 2 * (X*Y) p + (X*X) p ∂μ.toMeasure := by
        apply integral_congr_ae
        exact Eventually.of_forall fun p => by change (Y p-X p)^2 = Y p*Y p-2*(X p*Y p)+X p*X p; ring
      _ = (∫ p, W p ∂μ.toMeasure) - 2 * (∫ p, (X*Z) p ∂μ.toMeasure) +
          (∫ p, (X*X) p ∂μ.toMeasure) := by
        have hD : Integrable (fun p => (Y*Y) p - 2*(X*Y) p) μ.toMeasure := hYY.sub hXY₂
        rw [integral_add hD hXX, integral_sub hYY hXY₂, integral_const_mul, hYYe, hXYe]
      _ = _ := by
        have hD : Integrable (fun p => W p - 2*(X*Z) p) μ.toMeasure := hWi.sub hXZ₂
        rw [integral_add hD hXX, integral_sub hWi hXZ₂, integral_const_mul]
  change (∫ p, (Y p-X p)^2 ∂μ.toMeasure) ≤ _
  let b := ‖F.operator t (f*f) - f*f‖ + 2*‖F.operator t f-f‖
  change _ ≤ b
  have hConst : (∫ _ : Path E, b ∂μ.toMeasure) = b := by simp
  rw [he, ← hConst]
  apply integral_mono (hWi.sub hXZ₂ |>.add hXX) (integrable_const _)
  intro p
  have h₁ : ‖W p - X p*X p‖ ≤ ‖F.operator t g - g‖ :=
    (F.operator t g-g).toBCF.norm_coe_le_norm (x p)
  have h₂ : ‖Z p - X p‖ ≤ ‖F.operator t f - f‖ := (F.operator t f-f).toBCF.norm_coe_le_norm (x p)
  have hb : ‖2*(X p*(Z p-X p))‖ ≤ 2*‖F.operator t f-f‖ := by
    rw [norm_mul, norm_mul, Real.norm_ofNat]
    calc
      _ ≤ 2 * (1 * ‖F.operator t f-f‖) := by gcongr; exact hX.2 p
      _ = _ := by rw [one_mul]
  change W p - 2*(X p*Z p) + X p*X p ≤ ‖F.operator t g-g‖ + 2*‖F.operator t f-f‖
  calc
    _ = (W p-X p*X p) - 2*(X p*(Z p-X p)) := by ring
    _ ≤ ‖W p-X p*X p‖ + ‖2*(X p*(Z p-X p))‖ := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      linarith only [le_abs_self (W p-X p*X p), neg_le_abs (2*(X p*(Z p-X p)))]
    _ ≤ _ := add_le_add h₁ hb

private theorem norm_le_add_sq_div (z : ℝ) {d : ℝ} (hd : 0 < d) : ‖z‖ ≤ d + z^2/d := by
  by_cases hz : ‖z‖ ≤ d
  · exact hz.trans (le_add_of_nonneg_right (div_nonneg (sq_nonneg z) hd.le))
  · have hMul : ‖z‖ * d ≤ z^2 := by
      calc
        _ ≤ ‖z‖*‖z‖ := mul_le_mul_of_nonneg_left (le_of_not_ge hz) (norm_nonneg _)
        _ = _ := by rw [← pow_two, Real.norm_eq_abs, sq_abs]
    exact ((le_div_iff₀ hd).mpr hMul).trans (le_add_of_nonneg_left hd.le)

variable [LocallyCompactSpace E]

/-- Uniform norm control on a norm-one test and on its square controls
the size of its changes after every finite stopping time. -/
theorem StrongMarkovLaw.measure_stopped_oscillation_le_of_semigroup_bounds
    (h : StrongMarkovLaw P μ) (F : IsFeller P)
    (hτ : IsStoppingTime pathFiltration (fun p => (τ p : WithTop Time)))
    (T : Time) (f : C₀(E, ℝ)) (hf : ‖f‖ ≤ 1) {ε r : ℝ≥0} (hε : 0 < ε) (hr : 0 < r)
    (hs : ∀ u ≤ T, ‖F.operator u f - f‖ ≤ (ε:ℝ)/2)
    (hq : ‖F.operator T (f*f) - f*f‖ + 2 * ‖F.operator T f-f‖ ≤ ((ε:ℝ)*(r:ℝ)/4)^2) :
    μ.toMeasure {p | ∃ u ≤ T, (ε:ℝ) < ‖f (p (τ p+u)) - f (p (τ p))‖} ≤ (r:ℝ≥0∞) := by
  let d := (ε:ℝ)*(r:ℝ)/4
  have hd : 0 < d := by dsimp [d]; positivity
  let K (p : Path E) := f (p (τ p+T)) - f (p (τ p))
  have hm (a : Time) : Measurable (fun p : Path E => p (τ p+a)) := by
    let hₐ := pathStoppingTime_add hτ a
    exact (measurable_stopped_pathEvaluation hₐ).mono hₐ.measurableSpace_le le_rfl
  have hK : Measurable K := (f.continuous.measurable.comp (hm T)).sub
    (f.continuous.measurable.comp (by simpa only [add_zero] using hm 0))
  have hKb (p : Path E) : ‖K p‖ ≤ 2 := by
    have h₁ : ‖f (p (τ p+T))‖ ≤ 1 := (f.toBCF.norm_coe_le_norm (p (τ p+T))).trans hf
    have h₂ : ‖f (p (τ p))‖ ≤ 1 := (f.toBCF.norm_coe_le_norm (p (τ p))).trans hf
    exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by norm_num))
  have hKi : Integrable K μ.toMeasure :=
    Integrable.of_bound hK.aestronglyMeasurable 2 (Eventually.of_forall hKb)
  have hK2 : Integrable (fun p => (K p)^2) μ.toMeasure := by
    apply Integrable.of_bound (hK.pow_const 2).aestronglyMeasurable 4
    filter_upwards with p
    rw [norm_pow]
    nlinarith [hKb p, norm_nonneg (K p)]
  have hKQ : (∫ p, (K p)^2 ∂μ.toMeasure) ≤ d^2 :=
    (h.integral_sq_stopped_increment_le F hτ T f hf).trans hq
  have hK1 : (∫ p, ‖K p‖ ∂μ.toMeasure) ≤ 2*d := by
    have hI : Integrable (fun p => d + (K p)^2/d) μ.toMeasure :=
      (integrable_const d).add (hK2.div_const d)
    calc
      _ ≤ ∫ p, d + (K p)^2/d ∂μ.toMeasure :=
        integral_mono hKi.norm hI (fun p => norm_le_add_sq_div (K p) hd)
      _ = d + (∫ p, (K p)^2 ∂μ.toMeasure)/d := by
        have hDiv : (∫ p, (K p)^2/d ∂μ.toMeasure) = (∫ p, (K p)^2 ∂μ.toMeasure)/d := integral_div _ _
        rw [integral_add (integrable_const d) (hK2.div_const d), hDiv]
        simp
      _ ≤ d + d^2/d := by gcongr
      _ = 2*d := by field_simp; ring
  have he : ENNReal.ofReal (2*d) = ((ε/2 : ℝ≥0):ℝ≥0∞) * (r:ℝ≥0∞) := by
    rw [← ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal]
    congr 1
    simp only [d, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_ofNat]
    ring
  have hB := (h.mul_measure_stopped_oscillation_le F hτ T f hf ε hs).trans
    (ENNReal.ofReal_le_ofReal hK1)
  rw [he] at hB
  have hHalf : (ε/2 : ℝ≥0) ≠ 0 := (half_pos hε).ne'
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.coe_ne_zero.mpr hHalf) ENNReal.coe_ne_top).mp hB

end ISDE
