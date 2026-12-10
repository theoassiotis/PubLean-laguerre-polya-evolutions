module

public import GLNSpde.Entire.GLLogarithmicCoefficients
public import GLNSpde.Finite.PolynomialPath
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Finite logarithmic coefficients for the alternative limit proof of
Proposition 2.19. The main input is the polynomial calculation of
Proposition 2.17, differentiated after its normalized logarithmic transform. -/

@[expose] public section

open Filter
open scoped BigOperators Topology

namespace GLNSpde
open Draft

variable {n : ℕ}

theorem one_sub_mul_ofReal_ne_zero (x : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    1 - z * (x : ℂ) ≠ 0 := by
  intro h
  have hEq := (sub_eq_zero.mp h).symm
  have hIm : z.im * x = 0 := by simpa [Complex.mul_im] using congrArg Complex.im hEq
  have hx := (mul_eq_zero.mp hIm).resolve_left hz
  simp [hx] at hEq

theorem reversePolynomial_ne_zero_of_im_ne_zero (x : Fin n → ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    reversePolynomial x z ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => one_sub_mul_ofReal_ne_zero (x i) hz

private theorem omitOne_div_reversePolynomial (x : Fin n → ℝ) (i : Fin n) {z : ℂ}
    (hz : reversePolynomial x z ≠ 0) :
    omitOne x i z / reversePolynomial x z = (1 - z * (x i : ℂ))⁻¹ := by
  have h := reversePolynomial_factor x i z
  have hprod : (1 - z * (x i : ℂ)) * omitOne x i z ≠ 0 := h ▸ hz
  rw [h, div_eq_mul_inv, mul_inv_rev, ← mul_assoc,
    mul_inv_cancel₀ ((mul_ne_zero_iff.mp hprod).2), one_mul]

theorem entireLogDerivative_reversePolynomial (x : Fin n → ℝ) {z : ℂ}
    (hz : reversePolynomial x z ≠ 0) :
    entireLogDerivative (reversePolynomialEntire x) z =
      ∑ i, -(x i : ℂ) / (1 - z * (x i : ℂ)) := by
  change deriv (reversePolynomial x) z / reversePolynomial x z = _
  rw [(hasDerivAt_reversePolynomial x z).deriv, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_div_assoc, omitOne_div_reversePolynomial x i hz, div_eq_mul_inv]

private noncomputable def glLogRowJacobian (a : ℝ) (z : ℂ) : ℂ := -z / (1 - z * (a : ℂ))

private theorem hasDerivAt_glLogRowJacobian (a : ℝ) {z : ℂ} (h : 1 - z * (a : ℂ) ≠ 0) :
    HasDerivAt (glLogRowJacobian a) (-1 / (1 - z * (a : ℂ))^2) z := by
  have hd := ((hasDerivAt_id z).mul_const (a : ℂ)).const_sub (1 : ℂ)
  convert (hasDerivAt_id z).neg.fun_div hd h using 1
  · funext u
    simp [glLogRowJacobian, div_eq_mul_inv]
  · simp only [Pi.neg_apply, id_eq, one_mul]
    ring

/-- The scalar Brownian coefficient in the finite equation for `f′/f`. -/
noncomputable def glLogParticleNoise (a : ℝ) (z : ℂ) : ℂ := -(a : ℂ) / (1 - z * (a : ℂ))^2

private theorem glLogarithmicDrift_reversePolynomial (θ : ℝ) (x : Fin n → ℝ)
    (hx : ∀ i j, i ≠ j → x i = x j → x i = 0) {z : ℂ} (hz : reversePolynomial x z ≠ 0) :
    glLogarithmicDrift θ (reversePolynomialEntire x) z =
      ∑ i, (glLogRowJacobian (x i) z * (glFiniteDrift θ x i : ℂ) -
        (glLogRowJacobian (x i) z * (x i : ℂ))^2 / 2) := by
  have hJ (i : Fin n) : particleDerivative x i z / reversePolynomial x z = glLogRowJacobian (x i) z := by
    rw [particleDerivative, mul_div_assoc, omitOne_div_reversePolynomial x i hz]
    rfl
  rw [glLogarithmicDrift_eq_normalized θ _ z hz]
  change glDrift θ (reversePolynomial x) z / reversePolynomial x z -
    covariationDensity (reversePolynomial x) z z / (2 * reversePolynomial x z ^ 2) = _
  rw [← finiteGLDriftIdentity_of_nonzero_distinct θ x hx z,
    ← finiteGLCovariationIdentity_proved n x z z, Finset.sum_div, Finset.sum_div,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hJ i]
  unfold glMartingaleCoefficient
  field_simp [hz]

/-- The finite Itô drift for `f′/f` is exactly the derivative in (53).
The equality also permits repeated zero coordinates. -/
theorem deriv_glLogarithmicDrift_reversePolynomial (θ : ℝ) (x : Fin n → ℝ)
    (hx : ∀ i j, i ≠ j → x i = x j → x i = 0) {z : ℂ} (hz : z.im ≠ 0) :
    deriv (glLogarithmicDrift θ (reversePolynomialEntire x)) z =
      ∑ i, (-(glFiniteDrift θ x i : ℂ) / (1 - z * (x i : ℂ))^2 -
        z * (x i : ℂ)^2 / (1 - z * (x i : ℂ))^3) := by
  have hEvent : glLogarithmicDrift θ (reversePolynomialEntire x) =ᶠ[𝓝 z]
      fun w => ∑ i, (glLogRowJacobian (x i) w * (glFiniteDrift θ x i : ℂ) -
        (glLogRowJacobian (x i) w * (x i : ℂ))^2 / 2) := by
    filter_upwards [(isOpen_ne_fun Complex.continuous_im continuous_const).mem_nhds hz] with w hw
    exact glLogarithmicDrift_reversePolynomial θ x hx (reversePolynomial_ne_zero_of_im_ne_zero x hw)
  rw [hEvent.deriv_eq]
  have hPart (i : Fin n) : HasDerivAt
      (fun w => glLogRowJacobian (x i) w * (glFiniteDrift θ x i : ℂ) -
        (glLogRowJacobian (x i) w * (x i : ℂ))^2 / 2)
      (-(glFiniteDrift θ x i : ℂ) / (1 - z * (x i : ℂ))^2 -
        z * (x i : ℂ)^2 / (1 - z * (x i : ℂ))^3) z := by
    have h := hasDerivAt_glLogRowJacobian (x i) (one_sub_mul_ofReal_ne_zero _ hz)
    convert (h.mul_const (glFiniteDrift θ x i : ℂ)).fun_sub
      (((h.mul_const (x i : ℂ)).pow 2).div_const 2) using 1
    unfold glLogRowJacobian
    norm_num only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
    field_simp [one_sub_mul_ofReal_ne_zero (x i) hz]
  exact (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hPart i)).deriv

private theorem logarithmicCovariationKernel_reversePolynomial
    (x : Fin n → ℝ) {z w : ℂ} (hz : reversePolynomial x z ≠ 0) (hw : reversePolynomial x w ≠ 0) :
    logarithmicCovariationKernel (reversePolynomialEntire x) z w =
      ∑ i, (glLogRowJacobian (x i) z * (x i : ℂ)) * (glLogRowJacobian (x i) w * (x i : ℂ)) := by
  have hJ (u : ℂ) (hu : reversePolynomial x u ≠ 0) (i : Fin n) :
      particleDerivative x i u / reversePolynomial x u = glLogRowJacobian (x i) u := by
    rw [particleDerivative, mul_div_assoc, omitOne_div_reversePolynomial x i hu]
    rfl
  change covariationDensity (reversePolynomial x) z w / (reversePolynomial x z * reversePolynomial x w) = _
  rw [← finiteGLCovariationIdentity_proved n x z w, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hJ z hz i, ← hJ w hw i]
  unfold glMartingaleCoefficient
  field_simp [hz, hw]

/-- The finite Brownian bilinear covariation is the mixed spectral
derivative of the normalized polynomial bracket, even when `z = w`. -/
theorem mixed_deriv_logarithmicCovariationKernel_reversePolynomial (x : Fin n → ℝ)
    {z w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    deriv (fun a => deriv (logarithmicCovariationKernel (reversePolynomialEntire x) a) w) z =
      ∑ i, glLogParticleNoise (x i) z * glLogParticleNoise (x i) w := by
  have hOpen (u : ℂ) (hu : u.im ≠ 0) : ∀ᶠ a in 𝓝 u, a.im ≠ 0 :=
    (isOpen_ne_fun Complex.continuous_im continuous_const).mem_nhds hu
  have hInner (a : ℂ) (ha : a.im ≠ 0) :
      deriv (logarithmicCovariationKernel (reversePolynomialEntire x) a) w =
        ∑ i, glLogRowJacobian (x i) a * (x i : ℂ) * glLogParticleNoise (x i) w := by
    have he : logarithmicCovariationKernel (reversePolynomialEntire x) a =ᶠ[𝓝 w]
        fun b => ∑ i, (glLogRowJacobian (x i) a * (x i : ℂ)) * (glLogRowJacobian (x i) b * (x i : ℂ)) := by
      filter_upwards [hOpen w hw] with b hb
      exact logarithmicCovariationKernel_reversePolynomial x
        (reversePolynomial_ne_zero_of_im_ne_zero x ha) (reversePolynomial_ne_zero_of_im_ne_zero x hb)
    rw [he.deriv_eq]
    rw [(HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
      ((hasDerivAt_glLogRowJacobian (x i) (one_sub_mul_ofReal_ne_zero _ hw)).mul_const
        (x i : ℂ)).const_mul (glLogRowJacobian (x i) a * (x i : ℂ)))).deriv]
    apply Finset.sum_congr rfl
    intro i _
    unfold glLogParticleNoise
    ring
  have he : (fun a => deriv (logarithmicCovariationKernel (reversePolynomialEntire x) a) w) =ᶠ[𝓝 z]
      fun a => ∑ i, glLogRowJacobian (x i) a * (x i : ℂ) * glLogParticleNoise (x i) w := by
    filter_upwards [hOpen z hz] with a ha using hInner a ha
  rw [he.deriv_eq]
  rw [(HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    (((hasDerivAt_glLogRowJacobian (x i) (one_sub_mul_ofReal_ne_zero _ hz)).mul_const
      (x i : ℂ)).mul_const (glLogParticleNoise (x i) w)))).deriv]
  apply Finset.sum_congr rfl
  intro i _
  unfold glLogParticleNoise
  ring

end GLNSpde
