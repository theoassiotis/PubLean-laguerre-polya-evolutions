import ISDE.HuaPickrellBesselAnalysis
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! The zero parameter check in Definition 5.2. At s = 0 the corrected
kernel is the reciprocal sine kernel, with the removable diagonal
intensity 1/(π z²) on both signed halves. -/

open Filter Set
open scoped Topology

namespace ISDE

open CauchyMoments

private theorem realBesselJ_series (a t : ℝ) (ht : 0 < t) :
    realBesselJ a t = (t/2)^a *
      ∑' n : ℕ, (1 / ((n.factorial : ℝ) * Real.Gamma (a+1+(n:ℝ)))) * (-(t/2)^2)^n := by
  apply Complex.ofReal_injective
  rw [realBesselJ_coe a t ht, Complex.ofReal_mul, Complex.besselJ]
  have hp : ((t:ℂ)/2)^(a:ℂ) = (((t/2)^a : ℝ) : ℂ) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.ofReal_cpow (by positivity : 0 ≤ t/2)]
  have ha : (a:ℂ) + 1 = ((a+1:ℝ):ℂ) := by push_cast; rfl
  have htarg : -((t:ℂ)/2)^2 = ((-(t/2)^2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hp, ha, htarg, regularized0F1_real]

private theorem halfGamma_product (n : ℕ) :
    (n.factorial : ℝ) * Real.Gamma ((n : ℝ)+1/2) =
      ((2*n).factorial : ℝ) * ((2 : ℝ)^(2*n : ℕ))⁻¹ * Real.sqrt Real.pi := by
  have h := Real.Gamma_mul_Gamma_add_half ((n : ℝ)+1/2)
  rw [show (n : ℝ) + 1/2 + 1/2 = (n : ℝ) + 1 by ring,
    show 2*((n : ℝ)+1/2) = ((2*n : ℕ):ℝ)+1 by push_cast; ring,
    show 1 - (((2*n : ℕ):ℝ)+1) = -((2*n : ℕ):ℝ) by ring,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast, mul_comm (Real.Gamma _)] at h
  exact h

private noncomputable def halfBesselAmplitude (t : ℝ) : ℝ :=
  Real.sqrt 2 / Real.sqrt Real.pi / Real.sqrt t

private theorem realBesselJ_neg_half (t : ℝ) (ht : 0 < t) :
    realBesselJ (-(1/2):ℝ) t = halfBesselAmplitude t * Real.cos t := by
  rw [realBesselJ_series _ _ ht, halfBesselAmplitude]
  have hAmp : (t/2)^(-(1/2):ℝ) * (Real.sqrt Real.pi)⁻¹ =
      Real.sqrt 2 / Real.sqrt Real.pi / Real.sqrt t := by
    rw [Real.rpow_neg (by positivity : 0 ≤ t/2), ← Real.sqrt_eq_rpow,
      Real.sqrt_div ht.le, inv_div]
    ring
  have hSeries :
      (∑' n : ℕ, (1 / ((n.factorial : ℝ) * Real.Gamma (-(1/2)+1+(n:ℝ)))) * (-(t/2)^2)^n) =
        (Real.sqrt Real.pi)⁻¹ * Real.cos t := by
    rw [Real.cos_eq_tsum, ← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [show -(1/2:ℝ)+1+(n:ℝ) = (n:ℝ)+1/2 by ring, halfGamma_product,
      neg_pow, ← pow_mul, div_pow]
    have h₂ : ((2 : ℝ)^(2*n : ℕ)) ≠ 0 := by positivity
    have hπ : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hf : ((2*n).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (2*n)
    field_simp [h₂, hπ, hf]
  rw [hSeries, ← mul_assoc, hAmp]

private theorem hasDerivAt_halfBesselAmplitude (t : ℝ) (ht : 0 < t) :
    HasDerivAt halfBesselAmplitude ((-(1/2):ℝ) / t * halfBesselAmplitude t) t := by
  have hs := (Real.hasDerivAt_sqrt ht.ne').inv (Real.sqrt_pos.mpr ht).ne'
  have h := hs.const_mul (Real.sqrt 2 / Real.sqrt Real.pi)
  have hss := Real.sq_sqrt ht.le
  have hss' : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  convert h using 1
  · funext x
    unfold halfBesselAmplitude
    exact div_eq_mul_inv _ _
  · rw [show (-(1/2):ℝ) / t = (-(1/2):ℝ) / (Real.sqrt t)^2 by rw [hss],
      halfBesselAmplitude]
    field_simp [hss']

private theorem realBesselJ_half (t : ℝ) (ht : 0 < t) :
    realBesselJ (1/2:ℝ) t = halfBesselAmplitude t * Real.sin t := by
  have h := ((hasDerivAt_halfBesselAmplitude t ht).mul (Real.hasDerivAt_cos t)).congr_of_eventuallyEq
    (by
      filter_upwards [Ioi_mem_nhds ht] with x hx
      exact (realBesselJ_neg_half x hx))
  have h' := hasDerivAt_realBesselJ (-(1/2):ℝ) t ht
  rw [show -(1/2:ℝ)+1 = 1/2 by norm_num, realBesselJ_neg_half t ht] at h'
  have he := h'.unique h
  linear_combination -he

private theorem zeroBesselY1 (z : ℝ) (hz : z ≠ 0) :
    huaPickrellBesselY1 0 z = Real.cos z⁻¹ := by
  have ha : 0 < |z| := abs_pos.mpr hz
  have hi : 0 < 1 / |z| := one_div_pos.mpr ha
  have hp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h₂ : Real.sqrt (2:ℝ) ≠ 0 := by positivity
  have hroot : Real.sqrt |z| * Real.sqrt (1 / |z|) = 1 := by
    rw [← Real.sqrt_mul ha.le, mul_one_div_cancel ha.ne', Real.sqrt_one]
  have hcos : Real.cos (1/|z|) = Real.cos z⁻¹ := by
    rcases hz.lt_or_gt with h | h
    · rw [abs_of_neg h, div_neg, Real.cos_neg, one_div]
    · rw [abs_of_pos h, one_div]
  unfold huaPickrellBesselY1
  norm_num only [mul_zero, zero_sub, zero_add, Real.Gamma_one_half_eq]
  rw [realBesselJ_neg_half _ hi, halfBesselAmplitude, hcos,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← Real.sqrt_eq_rpow]
  calc
    _ = Real.cos z⁻¹ / (Real.sqrt |z| * Real.sqrt (1 / |z|)) := by
      field_simp [hp, h₂]
    _ = _ := by rw [hroot, div_one]

private theorem zeroBesselY2 (z : ℝ) (hz : z ≠ 0) :
    huaPickrellBesselY2 0 z = Real.sin z⁻¹ := by
  have ha : 0 < |z| := abs_pos.mpr hz
  have hi : 0 < 1 / |z| := one_div_pos.mpr ha
  have hp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hroot : Real.sqrt |z| * Real.sqrt (1 / |z|) = 1 := by
    rw [← Real.sqrt_mul ha.le, mul_one_div_cancel ha.ne', Real.sqrt_one]
  have hsin : Real.sign z * Real.sin (1/|z|) = Real.sin z⁻¹ := by
    rcases hz.lt_or_gt with h | h
    · rw [Real.sign_of_neg h, abs_of_neg h, div_neg, Real.sin_neg, one_div]
      ring
    · rw [Real.sign_of_pos h, abs_of_pos h, one_div, one_mul]
  have hGamma : Real.Gamma (3/2) = (1/2) * Real.sqrt Real.pi := by
    simpa only [show (1/2:ℝ)+1 = 3/2 by norm_num, Real.Gamma_one_half_eq] using
      Real.Gamma_add_one (by norm_num : (1/2:ℝ) ≠ 0)
  unfold huaPickrellBesselY2
  norm_num only [mul_zero, zero_add]
  rw [realBesselJ_half _ hi, halfBesselAmplitude, hGamma, ← Real.sqrt_eq_rpow]
  calc
    _ = (Real.sign z * Real.sin (1/|z|)) / (Real.sqrt |z| * Real.sqrt (1 / |z|)) := by
      have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
      field_simp [hp]
      linear_combination (Real.sign z * Real.sin (1/|z|)) * hs
    _ = _ := by rw [hroot, div_one, hsin]

private theorem zeroBesselCoefficient :
    huaPickrellBesselCoefficient 0 = (1 : ℝ) / Real.pi := by
  unfold huaPickrellBesselCoefficient
  norm_num [Real.Gamma_one, Real.Gamma_nat_eq_factorial]

/-- The off-diagonal inverse sine formula for all nonzero signed points. -/
theorem huaPickrellBesselKernel_zero_offDiagonal {z w : ℝ}
    (hz : z ≠ 0) (hw : w ≠ 0) (hzw : z ≠ w) :
    huaPickrellBesselKernel 0 z w = (1/Real.pi) * (Real.sin (w⁻¹-z⁻¹)/(z-w)) := by
  rw [huaPickrellBesselKernel_of_ne _ _ _ hzw, zeroBesselY1 _ hz, zeroBesselY1 _ hw,
    zeroBesselY2 _ hz, zeroBesselY2 _ hw, zeroBesselCoefficient, Real.sin_sub]
  ring

/-- In particular the corrected Sine intensity is positive on the
negative half-line as well as the positive half-line. -/
theorem huaPickrellBesselKernel_zero_diagonal {z : ℝ} (hz : z ≠ 0) :
    huaPickrellBesselKernel 0 z z = 1 / (Real.pi * z^2) := by
  have hEvent : ∀ᶠ x in 𝓝 z, x ≠ 0 := isOpen_ne.mem_nhds hz
  have hp := ((Real.hasDerivAt_cos z⁻¹).comp z (hasDerivAt_inv hz)).congr_of_eventuallyEq
    (hEvent.mono fun x hx => zeroBesselY1 x hx)
  have hq := ((Real.hasDerivAt_sin z⁻¹).comp z (hasDerivAt_inv hz)).congr_of_eventuallyEq
    (hEvent.mono fun x hx => zeroBesselY2 x hx)
  rw [huaPickrellBesselKernel_diagonal, zeroBesselY1 _ hz, zeroBesselY2 _ hz,
    hp.deriv, hq.deriv, zeroBesselCoefficient]
  calc
    _ = (1/Real.pi) * ((Real.sin z⁻¹)^2+(Real.cos z⁻¹)^2) / z^2 := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one, div_div]

end ISDE
