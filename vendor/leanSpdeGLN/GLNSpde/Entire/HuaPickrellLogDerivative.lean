import GLNSpde.Draft.Conditional
import GLNSpde.Entire.SignedCanonical
import OV.Zeros
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Calculus.DSlope




noncomputable section

open Filter Set
open scoped Topology

namespace GLNSpde
open Draft

private def hpCanonicalLogTerm (a : ℝ) (z : ℂ) : ℂ :=
  -z * (a : ℂ)^2 / (1 - z * (a : ℂ))

private theorem summable_hpCanonicalLogTerm {a : ℕ → ℝ}
    (ha : Summable (fun i => (a i)^2)) (z : ℂ) :
    Summable (fun i => hpCanonicalLogTerm (a i) z) := by
  have ha0 : Tendsto a atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Real.norm_eq_abs] using OV.tendsto_abs_of_summable_sq ha
  have hcast : Tendsto (fun i => (a i : ℂ)) atTop (𝓝 0) := by
    simpa only [Complex.ofReal_zero, Function.comp_def] using
      (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp ha0
  have hden : Tendsto (fun i => 1 - z * (a i : ℂ)) atTop (𝓝 1) := by
    simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (hcast.const_mul z)
  have hq : Tendsto (fun i => (1 - z * (a i : ℂ))⁻¹) atTop (𝓝 1) := by
    simpa only [inv_one] using hden.inv₀ one_ne_zero
  have hb : ∀ᶠ i in Filter.cofinite, ‖(1 - z * (a i : ℂ))⁻¹‖ < 2 := by
    rw [Nat.cofinite_eq_atTop]
    exact ((continuous_norm.tendsto (1 : ℂ)).comp hq).eventually_lt_const (by simp)
  apply (ha.mul_left (‖z‖ * 2)).of_norm_bounded_eventually
  filter_upwards [hb] with i hi
  simp only [hpCanonicalLogTerm, div_eq_mul_inv, norm_mul, norm_neg, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  calc
    _ ≤ (‖z‖ * (a i)^2) * 2 := mul_le_mul_of_nonneg_left hi.le (by positivity)
    _ = _ := by ring

theorem summable_genusOneLogTerm {a : ℕ → ℝ} (ha : Summable (fun i => (a i)^2)) (z : ℂ) :
    Summable (fun i => -z * (a i : ℂ)^2 / (1 - z * (a i : ℂ))) :=
  summable_hpCanonicalLogTerm ha z

private theorem logDeriv_ovFactor (a : ℝ) (z : ℂ) (hz : z * (a : ℂ) ≠ 1) :
    logDeriv (fun w => OV.factor (w * (a : ℂ))) z = hpCanonicalLogTerm a z := by
  have h := (hasDerivAt_id z).mul_const (a : ℂ)
  have hD := (h.const_sub 1).mul ((Complex.hasDerivAt_exp _).comp z h)
  have hE : HasDerivAt (fun w => OV.factor (w * (a : ℂ)))
      (OV.factor (z * (a : ℂ)) * hpCanonicalLogTerm a z) z := by
    simp only [OV.factor, id_eq, one_mul, Function.comp_apply] at hD ⊢
    change HasDerivAt (fun w => (1 - w * (a : ℂ)) * Complex.exp (w * (a : ℂ))) _ z at hD
    convert hD using 1
    unfold hpCanonicalLogTerm
    field_simp [sub_ne_zero.mpr hz.symm]
    ring
  rw [logDeriv_apply, hE.deriv, mul_div_cancel_left₀ _
    (mt (OV.factor_eq_zero_iff _).mp hz)]

private theorem logDeriv_ovCanonicalProduct {a : ℕ → ℝ}
    (ha : Summable (fun i => (a i)^2)) (z : ℂ) (hz : OV.canonicalProduct a z ≠ 0) :
    logDeriv (OV.canonicalProduct a) z = ∑' i, hpCanonicalLogTerm (a i) z := by
  have hn (i : ℕ) : z * (a i : ℂ) ≠ 1 := fun hi =>
    hz ((OV.canonicalProduct_eq_zero_iff ha z).mpr ⟨i,hi⟩)
  have hF (i : ℕ) : Differentiable ℂ (fun w => OV.factor (w * (a i : ℂ))) :=
    OV.factor_entire.comp (differentiable_id.mul_const _)
  have hm : Summable (fun i => logDeriv (fun w => OV.factor (w * (a i : ℂ))) z) := by
    simp_rw [logDeriv_ovFactor _ _ (hn _)]
    exact summable_hpCanonicalLogTerm ha z
  have h := logDeriv_tprod_eq_tsum isOpen_univ (mem_univ z)
    (f := fun i r => OV.factor (r * (a i : ℂ)))
    (fun i => mt (OV.factor_eq_zero_iff _).mp (hn i))
    (fun i => (hF i).differentiableOn) hm
    (OV.canonicalProduct_hasProdLocallyUniformlyOn ha).multipliableLocallyUniformlyOn hz
  change logDeriv (fun x => ∏' i, OV.factor (x * (a i : ℂ))) z = _
  simpa only [logDeriv_ovFactor _ _ (hn _)] using h

/-- The two genus-one factors with specified linear and quadratic
exponential coefficients. This allows a single canonical factor to be
removed while holding the quadratic coefficient fixed. -/
def pairedGenusOneProduct (γ e : ℝ) (a b : ℕ → ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(γ : ℂ) * z - (e : ℂ) / 2 * z^2) *
    OV.canonicalProduct a z * OV.canonicalProduct b z

theorem differentiable_pairedGenusOneProduct (γ e : ℝ) {a b : ℕ → ℝ}
    (ha : Summable (fun i => (a i)^2)) (hb : Summable (fun i => (b i)^2)) :
    Differentiable ℂ (pairedGenusOneProduct γ e a b) := by
  have h : Differentiable ℂ (fun z : ℂ => -(γ : ℂ) * z - (e : ℂ) / 2 * z^2) := by fun_prop
  exact ((Complex.differentiable_exp.comp h).mul (OV.canonicalProduct_entire ha)).mul
    (OV.canonicalProduct_entire hb)

theorem logDeriv_pairedGenusOneProduct (γ κ : ℝ) {a b : ℕ → ℝ}
    (ha : Summable (fun i => (a i)^2)) (hb : Summable (fun i => (b i)^2))
    (z : ℂ) (hz : pairedGenusOneProduct γ κ a b z ≠ 0) :
    logDeriv (pairedGenusOneProduct γ κ a b) z = -(γ : ℂ) - (κ : ℂ) * z +
      (∑' i, -z * (a i : ℂ)^2 / (1 - z * (a i : ℂ))) +
      ∑' i, -z * (b i : ℂ)^2 / (1 - z * (b i : ℂ)) := by
  let h (r : ℂ) := -(γ : ℂ) * r - (κ : ℂ) / 2 * r^2
  let e (r : ℂ) := Complex.exp (h r)
  let p := OV.canonicalProduct a
  let q := OV.canonicalProduct b
  change e z * p z * q z ≠ 0 at hz
  have hneE : e z ≠ 0 := Complex.exp_ne_zero _
  have hneP : p z ≠ 0 := fun h => hz (by rw [h, mul_zero, zero_mul])
  have hneQ : q z ≠ 0 := fun h => hz (by rw [h, mul_zero])
  have hD : HasDerivAt h (-(γ : ℂ) - (κ : ℂ) * z) z := by
    have hId := hasDerivAt_id z
    convert ((hId.const_mul (-(γ : ℂ))).sub
      ((hId.pow 2).const_mul ((κ : ℂ) / 2))) using 1
    · funext r
      simp [h, id]
    · norm_num [id]
      ring
  have hE : HasDerivAt e (e z * (-(γ : ℂ) - (κ : ℂ) * z)) z :=
    (Complex.hasDerivAt_exp (h z)).comp z hD
  have hLogE : logDeriv e z = -(γ : ℂ) - (κ : ℂ) * z := by
    rw [logDeriv_apply, hE.deriv, mul_comm, mul_div_cancel_right₀ _ hneE]
  have hP : DifferentiableAt ℂ p z := OV.canonicalProduct_entire ha z
  have hQ : DifferentiableAt ℂ q z := OV.canonicalProduct_entire hb z
  change logDeriv (e * p * q) z = _
  rw [logDeriv_mul (f := e * p) (g := q) z (mul_ne_zero hneE hneP) hneQ
      (hE.differentiableAt.mul hP) hQ,
    logDeriv_mul (f := e) (g := p) z hneE hneP hE.differentiableAt hP, hLogE]
  exact congrArg₂ (· + ·) (congrArg (_ + ·) (logDeriv_ovCanonicalProduct ha z hneP))
    (logDeriv_ovCanonicalProduct hb z hneQ)

private theorem logDeriv_ovE (w : OV.Parameters) (z : ℂ) (hz : OV.E w z ≠ 0) :
    logDeriv (OV.E w) z = -(w.gamma1 : ℂ) - (w.gamma2 : ℂ) * z +
      (∑' i, hpCanonicalLogTerm (w.pos i) z) + ∑' i, hpCanonicalLogTerm (-w.neg i) z :=
  logDeriv_pairedGenusOneProduct w.gamma1 w.gamma2 w.pos_sq_summable
    (by simpa using w.neg_sq_summable) z hz

/-- The signed canonical product logarithmic derivative with every particle
rank and with the excess square mass, at every point off its zero set. -/
theorem signedProduct_logDerivative (v : Upsilon) (z : ℂ)
    (hz : signedProduct (1/2) v z ≠ 0) :
    deriv (signedProduct (1/2) v) z / signedProduct (1/2) v z =
      (∑' i : ZeroIndex,
        ((signedParticle v i : ℂ) - (signedParticle v i : ℂ) / (1 - z * (signedParticle v i : ℂ)))) -
      (v.1.2.2.1 : ℂ) - ((v.1.2.2.2 - sumSquares v.1 : ℝ) : ℂ) * z := by
  let w := signedOVParameters v
  have he : OV.E w = signedProduct (1/2) v := funext (E_signedOVParameters v)
  rw [← he] at hz ⊢
  rw [← logDeriv_apply, logDeriv_ovE w z hz]
  have hγ : w.gamma2 = v.1.2.2.2 - sumSquares v.1 :=
    signedOVParameters_gamma2 v
  rw [hγ]
  have hnonzero (i : ZeroIndex) : z * (signedParticle v i : ℂ) ≠ 1 := by
    intro hi
    apply hz
    rw [OV.E_eq_zero_iff]
    cases i with
    | inl i =>
      right
      refine ⟨i, ?_⟩
      change z * ((-w.neg i : ℝ) : ℂ) = 1 at hi
      rw [Complex.ofReal_neg, mul_neg] at hi
      exact neg_eq_iff_eq_neg.mp hi
    | inr i => exact Or.inl ⟨i, hi⟩
  have hTerm (i : ZeroIndex) :
      (signedParticle v i : ℂ) - (signedParticle v i : ℂ) / (1 - z * (signedParticle v i : ℂ)) =
        hpCanonicalLogTerm (signedParticle v i) z := by
    let a : ℂ := signedParticle v i
    have hd : 1 - z * a ≠ 0 := sub_ne_zero.mpr (hnonzero i).symm
    change a - a / (1 - z * a) = -z * a^2 / (1 - z * a)
    calc
      _ = (a * (1 - z * a) - a) / (1 - z * a) := by
        rw [sub_div, mul_div_cancel_right₀ _ hd]
      _ = _ := by congr 1; ring
  simp_rw [hTerm]
  have hsum : (∑' i : ZeroIndex, hpCanonicalLogTerm (signedParticle v i) z) =
      (∑' i : ℕ, hpCanonicalLogTerm (-w.neg i) z) +
      ∑' i : ℕ, hpCanonicalLogTerm (w.pos i) z := by
    have hneg : Summable (fun i => (-w.neg i)^2) := by simpa using w.neg_sq_summable
    exact Summable.tsum_sum (summable_hpCanonicalLogTerm hneg z)
      (summable_hpCanonicalLogTerm w.pos_sq_summable z)
  rw [hsum]
  change -(v.1.2.2.1 : ℂ) - _ + _ + _ = _
  ring

/-- The trace in the canonical coordinates is the first coefficient in
Proposition 1.8. -/
theorem gammaHP_signedCanonicalHomeomorph (v : Upsilon) :
    gammaHP (signedCanonicalHomeomorph v).1 = v.1.2.2.1 := by
  rw [gammaHP, (signedCanonicalHomeomorph_jet v).first.deriv]
  simp

/-- The logarithmic derivative (67) for the actual LP state, expressed in
its canonical ranks and its first coefficient. -/
theorem huaPickrellEntire_logDerivative (f : LP (1/2)) (z : ℂ) (hz : f.1.1 z ≠ 0) :
    let v := signedCanonicalHomeomorph.symm f
    logDeriv f.1.1 z =
      (∑' i : ZeroIndex,
        ((signedParticle v i : ℂ) - (signedParticle v i : ℂ) / (1 - z * (signedParticle v i : ℂ)))) -
      (gammaHP f.1 : ℂ) - ((v.1.2.2.2 - sumSquares v.1 : ℝ) : ℂ) * z := by
  let v := signedCanonicalHomeomorph.symm f
  have hF : signedCanonicalHomeomorph v = f := signedCanonicalHomeomorph.apply_symm_apply f
  have hEq : (f.1.1 : ℂ → ℂ) = signedProduct (1/2) v := by
    rw [← hF]
    exact funext (signedCanonicalHomeomorph_apply v)
  have hGamma : gammaHP f.1 = v.1.2.2.1 := by
    rw [← hF, gammaHP_signedCanonicalHomeomorph]
  have hz' : signedProduct (1/2) v z ≠ 0 := by rwa [← hEq]
  change logDeriv f.1.1 z = _
  rw [logDeriv_apply, hEq, signedProduct_logDerivative v z hz', hGamma]

/-- The algebraic Itô adjustment for the logarithm in (68). The factor of
two in the SPDE quadratic variation cancels the usual Itô factor one half. -/
theorem hpNormalizedLogDrift (s : ℂ) (f : Entire) (z : ℂ) (hz : f.1 z ≠ 0) :
    hpDrift s f.1 z / f.1 z - covariationDensity f.1 z z / (f.1 z)^2 =
      -(2 * (s.im : ℂ) * z + z^2) - 2 * (s.re : ℂ) * z * logDeriv f.1 z -
        z^2 * (logDeriv f.1 z)^2 := by
  simp only [hpDrift, covariationDensity, ite_true, deriv₂, logDeriv_apply]
  field_simp [hz]
  ring

/-- Spectral differentiation of the normalized drift, with the coefficients of (68). -/
theorem deriv_hpNormalizedLogDrift (s : ℂ) (f : Entire) (z : ℂ) (hz : f.1 z ≠ 0) :
    deriv (fun r => hpDrift s f.1 r / f.1 r - covariationDensity f.1 r r / (f.1 r)^2) z =
      -2 * ((s.im : ℂ) + z) -
        2 * (s.re : ℂ) * deriv (fun r => r * logDeriv f.1 r) z -
        deriv (fun r => r^2 * (logDeriv f.1 r)^2) z := by
  let ψ := logDeriv f.1
  let A (r : ℂ) := -(2 * (s.im : ℂ) * r + r^2)
  let B (r : ℂ) := r * ψ r
  let C (r : ℂ) := r^2 * (ψ r)^2
  have hNear : ∀ᶠ r in 𝓝 z, f.1 r ≠ 0 :=
    f.1.continuous.continuousAt.eventually
      (isOpen_ne.mem_nhds (show f.1 z ∈ {w : ℂ | w ≠ 0} from hz))
  have hEq : (fun r => hpDrift s f.1 r / f.1 r - covariationDensity f.1 r r / (f.1 r)^2)
      =ᶠ[𝓝 z] A - (fun r => 2 * (s.re : ℂ) * B r) - C := by
    filter_upwards [hNear] with r hr
    change _ = A r - 2 * (s.re : ℂ) * B r - C r
    rw [hpNormalizedLogDrift s f r hr]
    dsimp [A, B, C, ψ]
    ring
  have hψ : DifferentiableAt ℂ ψ z := (f.2.deriv z).div (f.2 z) hz
  have hA : HasDerivAt A (-2 * ((s.im : ℂ) + z)) z := by
    have h := hasDerivAt_id z
    convert (((h.const_mul (2 * (s.im : ℂ))).add (h.pow 2)).neg) using 1
    · funext r
      simp [A, id]
    · norm_num [id]
      ring
  have hB : DifferentiableAt ℂ B z := differentiableAt_id.mul hψ
  have hC : DifferentiableAt ℂ C z := (differentiableAt_id.pow 2).mul (hψ.pow 2)
  rw [hEq.deriv_eq]
  exact ((hA.sub (hB.hasDerivAt.const_mul (2 * (s.re : ℂ)))).sub hC.hasDerivAt).deriv

/-- The normalized scale-two bracket density in (68). The divided slope
includes its actual derivative at the diagonal. -/
theorem hpNormalizedLogCovariation (f : Entire) (z w : ℂ) (hz : f.1 z ≠ 0) (hw : f.1 w ≠ 0) :
    2 * covariationDensity f.1 z w / (f.1 z * f.1 w) =
      -2 * z * w * dslope (logDeriv f.1) w z := by
  by_cases h : z = w
  · subst w
    rw [dslope_same]
    change _ = -2 * z * z * deriv (fun r => deriv f.1 r / f.1 r) z
    rw [deriv_fun_div (f.2.deriv z) (f.2 z) hz]
    simp only [covariationDensity, ite_true, deriv₂]
    field_simp [hz]
    ring
  · rw [dslope_of_ne _ h, slope_def_field]
    simp only [covariationDensity, ite_eq_right h, logDeriv_apply]
    field_simp [hz, hw, sub_ne_zero.mpr h]
    ring

end GLNSpde
