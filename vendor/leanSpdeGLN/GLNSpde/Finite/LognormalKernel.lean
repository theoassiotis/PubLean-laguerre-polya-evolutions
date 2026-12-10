module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The one-dimensional lognormal identities in (23)–(27), following the
model-specific computation used in Proposition 2.3. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace GLNSpde

/-- The drift of the logarithm in (24). -/
noncomputable def glLogDrift (θ : ℝ) (n : ℕ) : ℝ := (1 + θ) / 2 - n

/-- The scalar geometric Brownian coefficient from (23). -/
noncomputable def glGeometricDrift (θ : ℝ) (n : ℕ) : ℝ := 1 + θ / 2 - n

theorem glLogDrift_eq (θ : ℝ) (n : ℕ) :
    glLogDrift θ n = glGeometricDrift θ n - 1 / 2 := by
  unfold glLogDrift glGeometricDrift
  ring

noncomputable def glLogGap (θ : ℝ) (n : ℕ) (t x y : ℝ) : ℝ :=
  Real.log y - Real.log x - glLogDrift θ n * t

/-- The density in (24), used for positive times and spatial arguments. -/
noncomputable def glLognormalDensity (θ : ℝ) (n : ℕ) (t x y : ℝ) : ℝ :=
  (y * Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-(glLogGap θ n t x y) ^ 2 / (2 * t))

noncomputable def glLognormalWeighted (θ : ℝ) (n : ℕ) (t x y : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-(glLogGap θ n t x y) ^ 2 / (2 * t))

theorem glLognormalWeighted_eq (θ : ℝ) (n : ℕ) (t x : ℝ) {y : ℝ} (hy : 0 < y) :
    glLognormalWeighted θ n t x y = y * glLognormalDensity θ n t x y := by
  unfold glLognormalWeighted glLognormalDensity
  rw [mul_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hy.ne', one_mul]

/-- The rank shift of the normal density is an exponential tilt, with
exactly the time factor required by Proposition 2.3. -/
theorem glLognormalDensity_rank_shift (θ : ℝ) (n : ℕ) {t x y : ℝ}
    (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) :
    glLognormalDensity θ n t x y =
      Real.exp (-(θ / 2 - n) * t) * (y / x) * glLognormalDensity θ (n + 1) t x y := by
  have h :
      -(glLogGap θ n t x y) ^ 2 / (2 * t) =
        -(θ / 2 - n) * t + (Real.log y - Real.log x) +
          (-(glLogGap θ (n + 1) t x y) ^ 2 / (2 * t)) := by
    unfold glLogGap glLogDrift
    push_cast
    field_simp [ht.ne']
    ring
  simp only [glLognormalDensity, h, Real.exp_add, Real.exp_sub, Real.exp_log hx, Real.exp_log hy]
  ring

/-- The eigenvalue in Proposition 2.1 with its Vandermonde normalization. -/
noncomputable def glVandermondeRate (θ : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * ((n : ℝ) - 1) * (3 * θ + 2 - 4 * (n : ℝ)) / 12

theorem glVandermondeRate_succ_sub (θ : ℝ) (n : ℕ) :
    glVandermondeRate θ (n + 1) - glVandermondeRate θ n = (n : ℝ) * (θ / 2 - n) := by
  unfold glVandermondeRate
  push_cast
  ring

private theorem hasDerivAt_gaussianFactor {g : ℝ → ℝ} {g' x t : ℝ}
    (hg : HasDerivAt g g' x) (ht : 0 < t) (c : ℝ) :
    HasDerivAt (fun u => c * Real.exp (-(g u) ^ 2 / (2 * t)))
      (-(g x) * g' / t * (c * Real.exp (-(g x) ^ 2 / (2 * t)))) x := by
  have h : HasDerivAt (fun u => -(g u) ^ 2 / (2 * t)) (-(g x) * g' / t) x := by
    convert ((hg.fun_pow 2).fun_neg.div_const (2 * t)) using 1
    norm_num
    field_simp [ht.ne']
  simpa only [mul_assoc, mul_left_comm, mul_comm] using h.exp.const_mul c

theorem hasDerivAt_x_glLognormalDensity (θ : ℝ) (n : ℕ) {t x : ℝ}
    (ht : 0 < t) (hx : 0 < x) (y : ℝ) :
    HasDerivAt (fun u => glLognormalDensity θ n t u y)
      (glLogGap θ n t x y / (t * x) * glLognormalDensity θ n t x y) x := by
  have h₁ : HasDerivAt (fun u => glLogGap θ n t u y) (-x⁻¹) x := by
    simpa only [glLogGap, zero_sub] using
      ((hasDerivAt_const x (Real.log y)).fun_sub (Real.hasDerivAt_log hx.ne')).sub_const
        (glLogDrift θ n * t)
  have h := hasDerivAt_gaussianFactor h₁ ht ((y * Real.sqrt (2 * Real.pi * t))⁻¹)
  have he : -glLogGap θ n t x y * -x⁻¹ / t = glLogGap θ n t x y / (t * x) := by
    field_simp [ht.ne', hx.ne']
  rw [he] at h
  exact h

private theorem hasDerivAt_y_glLognormalWeighted (θ : ℝ) (n : ℕ) {t y : ℝ}
    (ht : 0 < t) (hy : 0 < y) (x : ℝ) :
    HasDerivAt (glLognormalWeighted θ n t x)
      (-glLogGap θ n t x y / (t * y) * glLognormalWeighted θ n t x y) y := by
  have h₁ : HasDerivAt (glLogGap θ n t x) y⁻¹ y :=
    ((Real.hasDerivAt_log hy.ne').sub_const (Real.log x)).sub_const (glLogDrift θ n * t)
  have h := hasDerivAt_gaussianFactor h₁ ht ((Real.sqrt (2 * Real.pi * t))⁻¹)
  have he : -glLogGap θ n t x y * y⁻¹ / t = -glLogGap θ n t x y / (t * y) := by
    field_simp [ht.ne', hy.ne']
  rw [he] at h
  exact h

private theorem tendsto_glLognormalWeighted (θ : ℝ) (n : ℕ) {t : ℝ}
    (ht : 0 < t) (x : ℝ) :
    Tendsto (glLognormalWeighted θ n t x) atTop (𝓝 0) := by
  have hg : Tendsto (glLogGap θ n t x) atTop atTop :=
    tendsto_atTop_add_const_right _ (-(glLogDrift θ n * t))
      (tendsto_atTop_add_const_right _ (-(Real.log x)) Real.tendsto_log_atTop)
  have hsq : Tendsto (fun y => (glLogGap θ n t x y) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hg
  have hv : Tendsto (fun y => -(glLogGap θ n t x y) ^ 2 / (2 * t)) atTop atBot :=
    by simpa only [Function.comp_def, neg_div] using
      tendsto_neg_atTop_atBot.comp (hsq.atTop_div_const (by positivity : 0 < 2 * t))
  change Tendsto (fun y => glLognormalWeighted θ n t x y) atTop (𝓝 0)
  simp only [glLognormalWeighted]
  simpa only [Function.comp_def, mul_zero] using
    (Real.tendsto_exp_atBot.comp hv).const_mul ((Real.sqrt (2 * Real.pi * t))⁻¹)

/-- The logged upper-tail derivative in Proposition 2.3 has a plus sign.
The differentiability and tail integrability are checked on the stated
positive range. -/
theorem glLognormalDensity_integral_deriv (θ : ℝ) (n : ℕ) {t x y : ℝ}
    (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) :
    (∫ z in Ioi y, deriv (fun u => glLognormalDensity θ n t u z) x) =
      (y / x) * glLognormalDensity θ n t x y := by
  let W := glLognormalWeighted θ n t x
  let g (z : ℝ) := -glLogGap θ n t x z / (t * z) * W z
  have hg (z : ℝ) (hz : 0 < z) : HasDerivAt W (g z) z :=
    hasDerivAt_y_glLognormalWeighted θ n ht hz x
  let c := max y (Real.exp (Real.log x + glLogDrift θ n * t))
  have hyc : y ≤ c := le_max_left _ _
  have hcn (z : ℝ) (hz : z ∈ Ioi c) : g z ≤ 0 := by
    have hz' : 0 < z := hy.trans (hyc.trans_lt hz)
    have he : Real.exp (Real.log x + glLogDrift θ n * t) ≤ z :=
      (le_max_right _ _).trans hz.le
    have hl := Real.log_le_log (Real.exp_pos _) he
    rw [Real.log_exp] at hl
    have hgap : 0 ≤ glLogGap θ n t x z := by unfold glLogGap; linarith
    apply mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hgap) (mul_nonneg ht.le hz'.le))
    unfold W glLognormalWeighted
    positivity
  have htail : IntegrableOn g (Ioi c) :=
    integrableOn_Ioi_deriv_of_nonpos'
      (fun z hz => hg z (hy.trans_le (hyc.trans hz))) hcn
      (tendsto_glLognormalWeighted θ n ht x)
  have hcont : ContinuousOn g (Icc y c) := by
    intro z hz
    have hz' := hy.trans_le hz.1
    have h1 : ContinuousAt (glLogGap θ n t x) z :=
      (((Real.hasDerivAt_log hz'.ne').sub_const (Real.log x)).sub_const
        (glLogDrift θ n * t)).continuousAt
    have h2 : ContinuousAt (fun u => t * u) z := continuous_const.continuousAt.mul continuous_id.continuousAt
    exact ((h1.neg.div h2 (mul_ne_zero ht.ne' hz'.ne')).mul (hg z hz').continuousAt).continuousWithinAt
  have hb : IntervalIntegrable g volume y c := hcont.intervalIntegrable_of_Icc hyc
  have hi : IntegrableOn g (Ioi y) :=
    (Ioc_union_Ioi_eq_Ioi hyc) ▸ IntegrableOn.union
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hyc).mp hb) htail
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto' (fun z hz => hg z (hy.trans_le hz)) hi
    (tendsto_glLognormalWeighted θ n ht x)
  have heq (z : ℝ) (hz : z ∈ Ioi y) : g z =
      -x * deriv (fun u => glLognormalDensity θ n t u z) x := by
    rw [(hasDerivAt_x_glLognormalDensity θ n ht hx z).deriv]
    change -glLogGap θ n t x z / (t * z) * glLognormalWeighted θ n t x z = _
    rw [glLognormalWeighted_eq θ n t x (hy.trans hz)]
    field_simp [ht.ne', hx.ne', (hy.trans hz).ne']
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul, zero_sub] at hFTC
  have hW : W y = y * glLognormalDensity θ n t x y := glLognormalWeighted_eq θ n t x hy
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hx.ne').mpr
  linarith only [hFTC, hW]

/-- The corrected scalar kernel identity needed by the determinant proof of
the adjacent-level intertwining (27). -/
theorem glLognormalDensity_intertwining_scalar (θ : ℝ) (n : ℕ) {t x y : ℝ}
    (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) :
    glLognormalDensity θ n t x y =
      Real.exp (-(θ / 2 - n) * t) *
        ∫ z in Ioi y, deriv (fun u => glLognormalDensity θ (n + 1) t u z) x := by
  rw [glLognormalDensity_integral_deriv θ (n + 1) ht hx hy,
    glLognormalDensity_rank_shift θ n ht hx hy, mul_assoc]

end GLNSpde
