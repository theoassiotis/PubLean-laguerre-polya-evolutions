module

public import LaguerrePolyaEvolutions.ProductProbes
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Complex.RealDeriv

/-! The deterministic parts of the reciprocal Itô identities (43)–(45),
including the axis substitutions used in the proof of Proposition 3.3. -/

@[expose] public section

open Filter
open scoped Topology

namespace LaguerrePolyaEvolutions

open GLNSpde.Draft

noncomputable def reciprocal (g : Entire) (z : ℂ) : ℂ := (g.1 z)⁻¹

theorem hasDerivAt_reciprocal (g : Entire) {z : ℂ} (hz : g.1 z ≠ 0) :
    HasDerivAt (reciprocal g) (-(deriv (g.1 : ℂ → ℂ) z) / (g.1 z) ^ 2) z := by
  exact (g.2 z).hasDerivAt.inv hz

theorem hasDerivAt_deriv_reciprocal (g : Entire) {z : ℂ} (hz : g.1 z ≠ 0) :
    HasDerivAt (deriv (reciprocal g))
      (2 * (deriv (g.1 : ℂ → ℂ) z) ^ 2 / (g.1 z) ^ 3 - deriv₂ (g.1 : ℂ → ℂ) z / (g.1 z) ^ 2) z := by
  let f : ℂ → ℂ := g.1
  have hf : Differentiable ℂ f := g.2
  have hev : deriv (reciprocal g) =ᶠ[𝓝 z] fun w => -(deriv f w) / (f w) ^ 2 := by
    filter_upwards [hf.continuous.continuousAt.eventually_ne hz] with w hw
    exact (hasDerivAt_reciprocal g hw).deriv
  have hd := (hf.deriv z).hasDerivAt.neg.div ((hf z).hasDerivAt.pow 2) (pow_ne_zero 2 hz)
  convert hd.congr_of_eventuallyEq hev using 1
  unfold deriv₂
  change _ = (-deriv (deriv f) z * f z ^ 2 - -deriv f z * (2 * f z ^ 1 * deriv f z)) / (f z ^ 2) ^ 2
  field_simp [show f z ≠ 0 from hz]
  ring

/-- Equation (43) at the level of drift coefficients, before the negative-axis substitution. -/
theorem reciprocal_positive_drift (θ : ℝ) (κ : PositiveBranch) (g : EPlus)
    {z : ℂ} (hz : g.1.1 z ≠ 0) :
    -positiveDrift θ κ (g.1.1 : ℂ → ℂ) z / (g.1.1 z) ^ 2 + Q g.1 z z / (g.1.1 z) ^ 3 =
      κ.kappa / 2 * z * reciprocal g.1 z + (θ : ℂ) / 2 * z * deriv (reciprocal g.1) z +
        z ^ 2 / 2 * deriv₂ (reciprocal g.1) z := by
  rw [(hasDerivAt_reciprocal g.1 hz).deriv, deriv₂, (hasDerivAt_deriv_reciprocal g.1 hz).deriv]
  simp only [positiveDrift, glDrift, Q, covariationDensity, ite_true, reciprocal]
  field_simp [hz]
  ring

/-- Equation (44) at the level of drift coefficients, before the imaginary-axis substitution. -/
theorem reciprocal_signed_drift (a b : ℝ) (g : E) {z : ℂ} (hz : g.1.1 z ≠ 0) :
    -signedDrift a b (g.1.1 : ℂ → ℂ) z / (g.1.1 z) ^ 2 + QHP g.1 z z / (g.1.1 z) ^ 3 =
      (2 * (b : ℂ) * z + z ^ 2) * reciprocal g.1 z - 2 * (a : ℂ) * z * deriv (reciprocal g.1) z +
        z ^ 2 * deriv₂ (reciprocal g.1) z := by
  rw [(hasDerivAt_reciprocal g.1 hz).deriv, deriv₂, (hasDerivAt_deriv_reciprocal g.1 hz).deriv]
  simp only [signedDrift, hpDrift, QHP, Q, covariationDensity, ite_true, reciprocal]
  field_simp [hz]
  ring

/-- The bilinear coefficient in (45), with bracket multiplier 1 or 2. -/
theorem reciprocal_cross_covariation (c : ℂ) (g : Entire) {z w : ℂ} (hzw : z ≠ w)
    (hz : g.1 z ≠ 0) (hw : g.1 w ≠ 0) :
    -(1 : ℂ) / (g.1 z) ^ 2 * (-(1 : ℂ) / (g.1 w) ^ 2) * (c * Q g z w) =
      c * (z * w / (z - w)) *
        (deriv (reciprocal g) z * reciprocal g w - reciprocal g z * deriv (reciprocal g) w) := by
  rw [(hasDerivAt_reciprocal g hz).deriv, (hasDerivAt_reciprocal g hw).deriv]
  simp only [Q, covariationDensity, ite_eq_right hzw, reciprocal]
  field_simp [hz, hw, sub_ne_zero.mpr hzw]
  ring

private theorem hasDerivAt_along {f : ℂ → ℂ} {f' a : ℂ} {v : ℝ}
    (h : HasDerivAt f f' (a * (v : ℂ))) :
    HasDerivAt (fun u : ℝ => f (a * (u : ℂ))) (a * f') v := by
  have hlin : HasDerivAt (fun z : ℂ => a * z) a (v : ℂ) := by
    simpa using (hasDerivAt_id (v : ℂ)).const_mul a
  simpa only [Function.comp_apply, mul_comm f' a] using (h.comp (v : ℂ) hlin).comp_ofReal

private theorem deriv_reciprocal_along (g : Entire) (a : ℂ) {v : ℝ}
    (hv : g.1 (a * (v : ℂ)) ≠ 0) :
    HasDerivAt (fun u : ℝ => reciprocal g (a * (u : ℂ)))
      (a * deriv (reciprocal g) (a * (v : ℂ))) v :=
  hasDerivAt_along (hasDerivAt_reciprocal g hv).differentiableAt.hasDerivAt

private theorem deriv₂_reciprocal_along (g : Entire) (a : ℂ) {v : ℝ}
    (hv : g.1 (a * (v : ℂ)) ≠ 0) :
    HasDerivAt (deriv (fun u : ℝ => reciprocal g (a * (u : ℂ))))
      (a ^ 2 * deriv₂ (reciprocal g) (a * (v : ℂ))) v := by
  have hc : Continuous (fun u : ℝ => g.1 (a * (u : ℂ))) := by fun_prop
  have hlocal : deriv (fun u : ℝ => reciprocal g (a * (u : ℂ))) =ᶠ[𝓝 v]
      (fun u : ℝ => a * deriv (reciprocal g) (a * (u : ℂ))) := by
    filter_upwards [hc.continuousAt.eventually_ne hv] with u hu
    exact (deriv_reciprocal_along g a hu).deriv
  have hd : HasDerivAt (deriv (reciprocal g))
      (deriv₂ (reciprocal g) (a * (v : ℂ))) (a * (v : ℂ)) :=
    (hasDerivAt_deriv_reciprocal g hv).differentiableAt.hasDerivAt
  have h := ((hasDerivAt_along hd).const_mul a).congr_of_eventuallyEq hlocal
  simpa only [pow_two, mul_assoc] using h

theorem positiveProbe_complex (g : EPlus) (s : ℝ) :
    (positiveProbe g s : ℂ) = reciprocal g.1 (-(s : ℂ)) := by
  rw [positiveProbe, reciprocal, positive_eval_neg_real, Complex.ofReal_re, Complex.ofReal_inv]

theorem positive_eval_neg_ne_zero (g : EPlus) {s : ℝ} (hs : 0 ≤ s) :
    g.1.1 (-(s : ℂ)) ≠ 0 := by
  intro h
  have hle := positive_eval_neg_re_ge_one g s hs
  rw [h, Complex.zero_re] at hle
  exact zero_lt_one.not_ge hle

theorem positiveProbe_first_axis_deriv (g : EPlus) {s : ℝ} (hs : 0 < s) :
    ((deriv (positiveProbe g) s : ℝ) : ℂ) = -deriv (reciprocal g.1) (-(s : ℂ)) := by
  have hz := positive_eval_neg_ne_zero g hs.le
  have he : (fun u : ℝ => (positiveProbe g u : ℂ)) =
      fun u : ℝ => reciprocal g.1 (-(u : ℂ)) := funext (positiveProbe_complex g)
  have hx : HasDerivAt (fun u : ℝ => (positiveProbe g u : ℂ))
      (-deriv (reciprocal g.1) (-(s : ℂ))) s := by
    rw [he]
    simpa only [neg_one_mul] using deriv_reciprocal_along g.1 (-1) (by simpa using hz)
  have hreal := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hx
  have hreal' : HasDerivAt (positiveProbe g) ((-deriv (reciprocal g.1) (-(s : ℂ))).re) s := by
    change HasDerivAt (fun u : ℝ => (↑(positiveProbe g u) : ℂ).re) _ _ at hreal
    simpa only [Complex.ofReal_re, Complex.reCLM_apply] using hreal
  rw [hreal'.deriv]
  exact hreal'.ofReal_comp.unique hx

theorem positiveProbe_second_axis_deriv (g : EPlus) {s : ℝ} (hs : 0 < s) :
    ((deriv (deriv (positiveProbe g)) s : ℝ) : ℂ) = deriv₂ (reciprocal g.1) (-(s : ℂ)) := by
  have hlocal : (fun u : ℝ => ((deriv (positiveProbe g) u : ℝ) : ℂ)) =ᶠ[𝓝 s]
      (fun u => -deriv (reciprocal g.1) (-(u : ℂ))) := by
    filter_upwards [Ioi_mem_nhds hs] with u hu
    exact positiveProbe_first_axis_deriv g hu
  have hz := positive_eval_neg_ne_zero g hs.le
  have hd : HasDerivAt (deriv (reciprocal g.1))
      (deriv₂ (reciprocal g.1) (-(s : ℂ))) (-(s : ℂ)) :=
    (hasDerivAt_deriv_reciprocal g.1 hz).differentiableAt.hasDerivAt
  have hc : HasDerivAt (fun u : ℝ => ((deriv (positiveProbe g) u : ℝ) : ℂ))
      (deriv₂ (reciprocal g.1) (-(s : ℂ))) s := by
    have hx := (hasDerivAt_along (a := (-1 : ℂ)) (v := s) (by simpa using hd)).neg
    exact (by simpa only [Pi.neg_def, neg_one_mul, neg_neg] using hx :
      HasDerivAt (fun u : ℝ => -deriv (reciprocal g.1) (-(u : ℂ)))
        (deriv₂ (reciprocal g.1) (-(s : ℂ))) s).congr_of_eventuallyEq hlocal
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hc
  have hr' : HasDerivAt (deriv (positiveProbe g))
      (deriv₂ (reciprocal g.1) (-(s : ℂ))).re s := by
    change HasDerivAt (fun u : ℝ => (↑(deriv (positiveProbe g) u : ℝ) : ℂ).re) _ _ at hr
    simpa only [Complex.ofReal_re, Complex.reCLM_apply] using hr
  rw [hr'.deriv]
  exact hr'.ofReal_comp.unique hc

theorem signedProbe_first_axis_deriv (g : E) (u : ℝ) :
    deriv (signedProbe g) u = Complex.I * deriv (reciprocal g.1) (Complex.I * (u : ℂ)) :=
  (deriv_reciprocal_along g.1 Complex.I (signed_eval_imaginary_ne_zero g u)).deriv

theorem signedProbe_second_axis_deriv (g : E) (u : ℝ) :
    deriv (deriv (signedProbe g)) u = -deriv₂ (reciprocal g.1) (Complex.I * (u : ℂ)) := by
  rw [show signedProbe g = (fun v : ℝ => reciprocal g.1 (Complex.I * (v : ℂ))) from rfl]
  simpa only [Complex.I_sq, neg_one_mul] using
    (deriv₂_reciprocal_along g.1 Complex.I (signed_eval_imaginary_ne_zero g u)).deriv

/-- The positive probe drift in the real variable after (43). -/
theorem positive_probe_drift_eq (θ : ℝ) (κ : PositiveBranch) (g : EPlus)
    {s : ℝ} (hs : 0 < s) :
    let z : ℂ := -(s : ℂ);
    -positiveDrift θ κ (g.1.1 : ℂ → ℂ) z / (g.1.1 z) ^ 2 + Q g.1 z z / (g.1.1 z) ^ 3 =
      (s : ℂ) ^ 2 / 2 * ((deriv (deriv (positiveProbe g)) s : ℝ) : ℂ) +
      (θ : ℂ) / 2 * (s : ℂ) * ((deriv (positiveProbe g) s : ℝ) : ℂ) -
      κ.kappa / 2 * (s : ℂ) * (positiveProbe g s : ℂ) := by
  dsimp only
  rw [reciprocal_positive_drift θ κ g (positive_eval_neg_ne_zero g hs.le),
    positiveProbe_complex, positiveProbe_first_axis_deriv g hs, positiveProbe_second_axis_deriv g hs]
  ring

/-- The signed probe drift in the real variable after (44). -/
theorem signed_probe_drift_eq (a b : ℝ) (g : E) (u : ℝ) :
    let z : ℂ := Complex.I * (u : ℂ);
    -signedDrift a b (g.1.1 : ℂ → ℂ) z / (g.1.1 z) ^ 2 + QHP g.1 z z / (g.1.1 z) ^ 3 =
      (u : ℂ) ^ 2 * deriv (deriv (signedProbe g)) u -
      2 * (a : ℂ) * (u : ℂ) * deriv (signedProbe g) u +
      (2 * Complex.I * (b : ℂ) * (u : ℂ) - (u : ℂ) ^ 2) * signedProbe g u := by
  dsimp only
  rw [reciprocal_signed_drift a b g (signed_eval_imaginary_ne_zero g u),
    signedProbe_first_axis_deriv, signedProbe_second_axis_deriv,
    show signedProbe g u = reciprocal g.1 (Complex.I * (u : ℂ)) from rfl, mul_pow, Complex.I_sq]
  ring

/-- Positive-axis form of (45), including the orientations of both derivatives. -/
theorem positive_probe_cross_covariation (g : EPlus) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hst : s ≠ t) :
    let z : ℂ := -(s : ℂ);
    let w : ℂ := -(t : ℂ);
    -(1 : ℂ) / (g.1.1 z) ^ 2 * (-(1 : ℂ) / (g.1.1 w) ^ 2) * Q g.1 z w =
      ((s * t / (s - t) : ℝ) : ℂ) *
        (((deriv (positiveProbe g) s : ℝ) : ℂ) * (positiveProbe g t : ℂ) -
          (positiveProbe g s : ℂ) * ((deriv (positiveProbe g) t : ℝ) : ℂ)) := by
  dsimp only
  have hst' : (s : ℂ) ≠ (t : ℂ) := fun h => hst (Complex.ofReal_injective h)
  rw [← one_mul (Q g.1 _ _), reciprocal_cross_covariation 1 g.1
    (fun h => hst' (neg_injective h)) (positive_eval_neg_ne_zero g hs.le)
    (positive_eval_neg_ne_zero g ht.le),
    positiveProbe_first_axis_deriv g hs, positiveProbe_first_axis_deriv g ht,
    positiveProbe_complex, positiveProbe_complex]
  push_cast
  rw [← neg_sub]
  simp only [one_mul, neg_mul_neg, div_neg]
  ring

/-- Imaginary-axis form of (45), retaining the signed factor two. -/
theorem signed_probe_cross_covariation (g : E) {u v : ℝ} (huv : u ≠ v) :
    let z : ℂ := Complex.I * (u : ℂ);
    let w : ℂ := Complex.I * (v : ℂ);
    -(1 : ℂ) / (g.1.1 z) ^ 2 * (-(1 : ℂ) / (g.1.1 w) ^ 2) * QHP g.1 z w =
      2 * ((u * v / (u - v) : ℝ) : ℂ) *
        (deriv (signedProbe g) u * signedProbe g v - signedProbe g u * deriv (signedProbe g) v) := by
  dsimp only
  have huv' : (u : ℂ) ≠ (v : ℂ) := fun h => huv (Complex.ofReal_injective h)
  rw [QHP, reciprocal_cross_covariation 2 g.1
    (fun h => huv' (mul_left_cancel₀ Complex.I_ne_zero h))
    (signed_eval_imaginary_ne_zero g u) (signed_eval_imaginary_ne_zero g v),
    signedProbe_first_axis_deriv, signedProbe_first_axis_deriv]
  change _ = 2 * _ *
    (Complex.I * deriv (reciprocal g.1) (Complex.I * (u : ℂ)) * reciprocal g.1 (Complex.I * (v : ℂ)) -
      reciprocal g.1 (Complex.I * (u : ℂ)) * (Complex.I * deriv (reciprocal g.1) (Complex.I * (v : ℂ))))
  push_cast
  rw [← mul_sub]
  field_simp [Complex.I_ne_zero, sub_ne_zero.mpr huv']

end LaguerrePolyaEvolutions
