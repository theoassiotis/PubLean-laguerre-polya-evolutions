import GLNSpde.Draft.Conditional
import GLNSpde.Entire.HPLimitResidual

/-! The first coefficient equation in Proposition 1.8 follows by
differentiating the entire SPDE at zero. -/

noncomputable section

open Filter MeasureTheory
open scoped NNReal

namespace GLNSpde
open Draft

private theorem lp_eval_zero {c : ℝ} (f : LP c) : f.1.1 0 = 1 := by
  obtain ⟨v, hv⟩ := f.property
  rw [hv 0]
  simp [signedProduct, canonicalFactor]

private theorem deriv_hpDrift_zero (s : ℂ) (f : Entire) :
    deriv (hpDrift s f.1) 0 =
      -(2 * (s.im : ℂ)) * f.1 0 - 2 * (s.re : ℂ) * deriv f.1 0 := by
  have h := hasDerivAt_id (0 : ℂ)
  have hq := h.pow 2
  have hA := (((h.const_mul (2 * (s.im : ℂ))).add hq).neg.mul (f.2 0).hasDerivAt)
  have hB := (h.const_mul (2 * (s.re : ℂ))).mul ((entireDeriv f).2 0).hasDerivAt
  have hC := hq.mul ((entireDeriv (entireDeriv f)).2 0).hasDerivAt
  have hFun : hpDrift s f.1 =
      -((fun y => 2 * (s.im : ℂ) * id y) + id ^ 2) * (f.1 : ℂ → ℂ) -
        ((fun y => 2 * (s.re : ℂ) * id y) * ((entireDeriv f).1 : ℂ → ℂ)) -
        (id ^ 2 * ((entireDeriv (entireDeriv f)).1 : ℂ → ℂ)) := by
    funext z
    simp only [hpDrift, deriv₂, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply,
      Pi.add_apply, Pi.pow_apply, id, entireDeriv, ContinuousMap.coe_mk]
  rw [hFun, ((hA.sub hB).sub hC).deriv]
  simp [id, entireDeriv]

/-- The coefficient equation of Proposition 1.8 follows from the SPDE
identity simultaneously at every time, for the supplied martingale witness. -/
theorem huaPickrell_gammaEquation_of_isSPDEMartingale (s : ℂ) {c : ℝ}
    {μ : PathLaw (LP c)} {M : Path (LP c) → Path Entire}
    (hM : isSPDEMartingale Subtype.val μ (hpDrift s) 2 M) :
    ∀ᵐ p ∂(μ : Measure (Path (LP c))), ∀ t,
      gammaHP (p t).1 = gammaHP (p 0).1 - (deriv (M p t).1 0).re +
        timeIntegral (fun r => 2 * (s.im - s.re * gammaHP (p r).1)) t := by
  filter_upwards [hM.2.1] with p hp t
  let G : C(LP c, Entire) :=
    ⟨fun f => hpApproxDriftEntire s (0, f.1),
      (continuous_hpApproxDriftEntire s).comp (continuous_const.prodMk continuous_subtype_val)⟩
  let D := G.comp p
  have hD (r : Time) (z : ℂ) : (D r).1 z = hpDrift s (p r).1.1 z :=
    hpApproxDrift_zero s _ z
  have hD' (r : Time) : deriv (D r).1 0 =
      -(2 * (s.im : ℂ)) - 2 * (s.re : ℂ) * deriv (p r).1.1 0 := by
    rw [show ((D r).1 : ℂ → ℂ) = hpDrift s (p r).1.1 from funext (hD r),
      deriv_hpDrift_zero, lp_eval_zero, mul_one]
  have hSPDE : ((p t).1.1 : ℂ → ℂ) =
      ((p 0).1.1 : ℂ → ℂ) + ((M p t).1 : ℂ → ℂ) +
        (fun z => timeIntegral (fun r => (D r).1 z) t) := by
    funext z
    simpa only [Pi.add_apply, hD] using hp t z
  have hDer := (((p 0).1.2 0).hasDerivAt.add ((M p t).2 0).hasDerivAt).add
    (hasDerivAt_entire_timeIntegral D t 0)
  rw [← hSPDE] at hDer
  have he := congrArg Complex.re hDer.deriv
  rw [Complex.add_re, Complex.add_re] at he
  have hJc : Continuous (fun r : ℝ => deriv (D r.toNNReal).1 0) :=
    (continuous_eval_const 0).comp (continuous_subtype_val.comp
      (continuous_entireDeriv.comp (D.continuous.comp continuous_real_toNNReal)))
  have hJ : -(timeIntegral (fun r => deriv (D r).1 0) t).re =
      timeIntegral (fun r => 2 * (s.im - s.re * gammaHP (p r).1)) t := by
    change (-Complex.reCLM) (∫ r : ℝ in 0..(t : ℝ), deriv (D r.toNNReal).1 0) = _
    rw [← (-Complex.reCLM).intervalIntegral_comp_comm (hJc.intervalIntegrable 0 t)]
    unfold timeIntegral
    apply intervalIntegral.integral_congr
    intro r _
    change -(deriv (D r.toNNReal).1 0).re = _
    rw [hD']
    have hTwoRe : (2 : ℂ).re = 2 := by norm_num
    have hTwoIm : (2 : ℂ).im = 0 := by norm_num
    simp only [gammaHP, Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, hTwoRe, hTwoIm, zero_mul, mul_zero, sub_zero,
      add_zero]
    ring
  rw [← hJ]
  unfold gammaHP
  linarith only [he]

end GLNSpde
