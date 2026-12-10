import ISDE.Approximation.SplineFourier
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic





open Filter MeasureTheory
open scoped ContDiff Topology FourierTransform

namespace ISDE.Approximation

private theorem two_pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity

/-- The paper's inverse transform of a scalar test, expressed in Mathlib's
frequency convention. -/
noncomputable def inverseFourierTest (g : ℝ → ℂ) (z : ℝ) : ℂ :=
  (((2 * Real.pi : ℝ) : ℂ))⁻¹ * (𝓕 g) (z / (2 * Real.pi))

theorem inverseFourierTest_eq (g : ℝ → ℂ) (z : ℝ) :
    inverseFourierTest g z =
      (((2 * Real.pi : ℝ) : ℂ))⁻¹ *
        ∫ y, Complex.exp ((-(y * z) : ℝ) * Complex.I) * g y := by
  unfold inverseFourierTest
  rw [Real.fourier_eq']
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  simp only [Real.inner_apply, smul_eq_mul]
  congr 3
  push_cast
  field_simp [Real.pi_ne_zero]

theorem integrable_inverseFourierTest {g : ℝ → ℂ} (hg : Integrable (𝓕 g)) :
    Integrable (inverseFourierTest g) := by
  have hf := hg.comp_mul_right' (inv_ne_zero two_pi_pos.ne')
  simp_rw [← div_eq_mul_inv] at hf
  exact hf.const_mul _

/-- Fourier inversion in the convention of §2.6. -/
theorem integral_phase_mul_inverseFourierTest {g : ℝ → ℂ}
    (hg : Integrable g) (hft : Integrable (𝓕 g)) {w : ℝ} (hc : ContinuousAt g w) :
    (∫ z, splineFourierPhase z w * inverseFourierTest g z) = g w := by
  let c : ℝ := 2 * Real.pi
  let F (x : ℝ) : ℂ := Complex.exp ((↑(c * (x * w))) * Complex.I) * (𝓕 g) x
  have hc0 : 0 < c := two_pi_pos
  have hc0' : ((c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
  have hphase (z : ℝ) : splineFourierPhase z w =
      Complex.exp ((↑(c * ((z / c) * w))) * Complex.I) := by
    unfold splineFourierPhase
    congr 2
    exact_mod_cast (show z * w = c * (z / c * w) by field_simp)
  calc
    (∫ z, splineFourierPhase z w * inverseFourierTest g z) =
        ((c : ℂ))⁻¹ * ∫ z, F (z / c) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      rw [hphase]
      unfold inverseFourierTest F
      change _ * ((c : ℂ)⁻¹ * (𝓕 g) (z / c)) = _
      ring
    _ = ∫ z, F z := by
      rw [Measure.integral_comp_div, abs_of_pos hc0, Complex.real_smul, ← mul_assoc,
        inv_mul_cancel₀ hc0', one_mul]
    _ = g w := by
      have h := hg.fourierInv_fourier_eq hft hc
      simpa only [Real.fourierInv_eq', Real.inner_apply, smul_eq_mul, F, c] using h

/-- Fubini for a jointly measurable bounded complex kernel paired with an
integrable function of its frequency variable and a finite law. -/
theorem integral_integral_mul_swap_of_bounded {V W : Type*}
    [MeasurableSpace V] [MeasurableSpace W] {μFreq : Measure V} [SFinite μFreq]
    (μ : Measure W) [IsFiniteMeasure μ]
    {K : V → W → ℂ} (hK : Measurable (Function.uncurry K)) {C : ℝ}
    (hbound : ∀ z w, ‖K z w‖ ≤ C) {h : V → ℂ} (hh : Integrable h μFreq) :
    (∫ z, (∫ w, K z w ∂μ) * h z ∂μFreq) = ∫ w, (∫ z, K z w * h z ∂μFreq) ∂μ := by
  have hi : Integrable (Function.uncurry fun z w => K z w * h z) (μFreq.prod μ) := by
    apply (hh.norm.mul_prod (integrable_const C)).mono'
    · exact hK.aestronglyMeasurable.mul (hh.aestronglyMeasurable.comp_fst (ν := μ))
    · exact Eventually.of_forall fun p => by
        change ‖K p.1 p.2 * h p.1‖ ≤ ‖h p.1‖ * C
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (hbound _ _) (norm_nonneg _)
  simpa only [integral_mul_const] using integral_integral_swap hi

private theorem charFun_eq_integral_phase (μ : Measure ℝ) (z : ℝ) :
    charFun μ z = ∫ w, splineFourierPhase z w ∂μ := by
  simp only [charFun_apply_real, splineFourierPhase, Complex.ofReal_mul]

/-- The normalized characteristic-function pairing in §2.6. -/
theorem integral_charFun_mul_inverseFourierTest (μ : Measure ℝ) [IsFiniteMeasure μ]
    {g : ℝ → ℂ} (hg : Integrable g) (hft : Integrable (𝓕 g)) (hc : Continuous g) :
    (∫ z, charFun μ z * inverseFourierTest g z) = ∫ w, g w ∂μ := by
  simp_rw [charFun_eq_integral_phase]
  have hm : Measurable (Function.uncurry splineFourierPhase) := by
    unfold Function.uncurry splineFourierPhase
    fun_prop
  rw [integral_integral_mul_swap_of_bounded μ hm (fun z w => (norm_splineFourierPhase z w).le)
    (integrable_inverseFourierTest hft)]
  exact integral_congr_ae (Eventually.of_forall fun w =>
    integral_phase_mul_inverseFourierTest hg hft hc.continuousAt)

/-- Equation (70) integrated against a spline law. The input is the
characteristic-function relation (69) between the two probability laws. -/
theorem integral_sub_eq_integral_splineFourierError (N : ℕ)
    (spline boundary : Measure ℝ) [IsProbabilityMeasure spline] [IsProbabilityMeasure boundary]
    (hchar : ∀ z, charFun boundary z = ∫ w, splineFourierFactor N z w ∂spline)
    {g : ℝ → ℂ} (hg : Integrable g) (hft : Integrable (𝓕 g)) (hc : Continuous g) :
    (∫ w, g w ∂boundary) - (∫ w, g w ∂spline) =
      ∫ w, splineFourierError (inverseFourierTest g) N w ∂spline := by
  have hi := integrable_inverseFourierTest hft
  have hm : Measurable (Function.uncurry (splineFourierFactor N)) := by
    unfold Function.uncurry splineFourierFactor
    fun_prop
  have hp : Measurable (Function.uncurry splineFourierPhase) := by
    unfold Function.uncurry splineFourierPhase
    fun_prop
  rw [← integral_charFun_mul_inverseFourierTest boundary hg hft hc,
    ← integral_charFun_mul_inverseFourierTest spline hg hft hc]
  have hb (μ : Measure ℝ) [IsProbabilityMeasure μ] :
      Integrable (fun z => charFun μ z * inverseFourierTest g z) := by
    exact hi.bdd_mul (measurable_charFun (μ := μ)).aestronglyMeasurable
      (Eventually.of_forall (norm_charFun_le_one (μ := μ)))
  rw [← integral_sub (hb boundary) (hb spline)]
  simp_rw [← sub_mul, hchar, charFun_eq_integral_phase]
  have hdiff (z : ℝ) :
      (∫ w, splineFourierFactor N z w ∂spline) - (∫ w, splineFourierPhase z w ∂spline) =
        ∫ w, splineFourierFactor N z w - splineFourierPhase z w ∂spline := by
    have hf : Integrable (fun w => splineFourierFactor N z w) spline := by
      apply (integrable_const (1 : ℝ)).mono'
      · exact (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      · exact Eventually.of_forall fun w => norm_splineFourierFactor_le_one N z w
    have he : Integrable (fun w => splineFourierPhase z w) spline := by
      apply (integrable_const (1 : ℝ)).mono'
      · exact (hp.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      · exact Eventually.of_forall fun w => (norm_splineFourierPhase z w).le
    exact (integral_sub hf he).symm
  simp_rw [hdiff]
  refine integral_integral_mul_swap_of_bounded spline (C := 2)
    (K := fun z w => splineFourierFactor N z w - splineFourierPhase z w)
    (hm.sub hp) (fun z w => ?_) hi
  exact (norm_sub_le _ _).trans
    (by simpa only [norm_splineFourierPhase, one_add_one_eq_two] using
      add_le_add_left (norm_splineFourierFactor_le_one N z w) 1)

/-- The base case of the uniform estimate once the rank-one spline law
satisfies (69). The threshold is uniform in the two laws. -/
theorem eventually_uniform_rankOne_spline_test {g : ℝ → ℂ}
    (hg : Integrable g) (hft : Integrable (𝓕 g)) (hc : Continuous g)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ (spline boundary : Measure ℝ)
      (_ : IsProbabilityMeasure spline) (_ : IsProbabilityMeasure boundary),
      (∀ z, charFun boundary z = ∫ w, splineFourierFactor N z w ∂spline) →
        ‖(∫ w, g w ∂boundary) - (∫ w, g w ∂spline)‖ < ε := by
  filter_upwards [eventually_uniform_splineFourierError (integrable_inverseFourierTest hft)
    (show 0 < ε / 2 by positivity)] with N hN
  intro spline boundary hs hb hchar
  letI := hs
  letI := hb
  rw [integral_sub_eq_integral_splineFourierError N spline boundary hchar hg hft hc]
  have hintegral := norm_integral_le_of_norm_le_const (μ := spline)
    (Eventually.of_forall fun w => (hN w).le)
  exact (by simpa using hintegral :
    ‖∫ w, splineFourierError (inverseFourierTest g) N w ∂spline‖ ≤ ε / 2).trans_lt (by linarith)

/-- A smooth compactly supported test has an integrable Fourier transform. -/
theorem integrable_fourier_of_contDiff_hasCompactSupport {g : ℝ → ℂ}
    (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) : Integrable (𝓕 g) := by
  let f := hs.toSchwartzMap hg
  exact (𝓕 f).integrable

end ISDE.Approximation
