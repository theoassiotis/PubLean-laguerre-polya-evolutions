module

public import LaguerrePolyaEvolutions.SignedMomentAlgebra
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Analytic.Uniqueness

/-! Canonical-series identities for (22)–(24) of Assiotis–Li,
arXiv:2611.08073v1, with locally uniform convergence and entire pole removal. -/

@[expose] public section

open Filter Finset
open scoped Topology BigOperators

namespace LaguerrePolyaEvolutions

open GLNSpde.Draft

/-- A nonzero evaluation excludes each canonical reciprocal-root pole. -/
theorem signed_denominator_ne_zero (g : E) {z : ℂ} (hz : g.1.1 z ≠ 0) (i : ℕ) :
    1-(signedRoot g i : ℂ)*z ≠ 0 := by
  intro hi
  apply hz
  rw [signed_eval]
  have hf : canonicalFactor (signedRoot g i) z = 0 := by
    simp [canonicalFactor, mul_comm z, hi]
  rw [tprod_of_exists_eq_zero ⟨i, hf⟩, mul_zero]

private theorem signedRoot_tendsto_zero (g : E) :
    Tendsto (signedRoot g) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.norm_eq_abs] using OV.tendsto_abs_of_summable_sq (summable_signedRoot_sq g)

private theorem signed_inverse_denominator_tendsto (g : E) (z : ℂ) :
    Tendsto (fun i => (1-(signedRoot g i : ℂ)*z)⁻¹) atTop (𝓝 1) := by
  have hy := Complex.continuous_ofReal.continuousAt.tendsto.comp (signedRoot_tendsto_zero g)
  have hd : Tendsto (fun i => 1-(signedRoot g i : ℂ)*z) atTop (𝓝 (1 : ℂ)) := by
    simpa using (tendsto_const_nhds.sub (hy.mul_const z))
  simpa using hd.inv₀ (by norm_num : (1 : ℂ) ≠ 0)

/-- Absolute summability of the series in (23), even with totalised values at poles.
The identity itself below is restricted to zero-free evaluations. -/
theorem summable_signed_covariance_series (g : E) (z w : ℂ) :
    Summable (fun i => (signedRoot g i : ℂ)^2 /
      ((1-(signedRoot g i : ℂ)*z)*(1-(signedRoot g i : ℂ)*w))) := by
  have hz : ∀ᶠ i in atTop, ‖(1-(signedRoot g i : ℂ)*z)⁻¹‖ ≤ 2 :=
    (signed_inverse_denominator_tendsto g z).norm.eventually_le_const (by norm_num)
  have hw : ∀ᶠ i in atTop, ‖(1-(signedRoot g i : ℂ)*w)⁻¹‖ ≤ 2 :=
    (signed_inverse_denominator_tendsto g w).norm.eventually_le_const (by norm_num)
  apply Summable.of_norm_bounded_eventually ((summable_signedRoot_sq g).mul_left 4)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hz, hw] with i hi hj
  rw [div_eq_mul_inv, mul_inv_rev, norm_mul, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  nlinarith [mul_nonneg (sq_nonneg (signedRoot g i))
    (sub_nonneg.mpr (mul_le_mul hj hi (norm_nonneg _) (by norm_num)))]

/-- Absolute summability of the logarithmic derivative series (22). -/
theorem summable_signed_log_series (g : E) (z : ℂ) :
    Summable (fun i => (signedRoot g i : ℂ)^2*z/(1-(signedRoot g i : ℂ)*z)) := by
  have h := (summable_signed_covariance_series g z 0).mul_right z
  simpa only [mul_zero, sub_zero, mul_one, div_mul_eq_mul_div] using h

private theorem canonicalFactor_logDeriv (y : ℝ) {z : ℂ}
    (hz : 1-(y : ℂ)*z ≠ 0) :
    logDeriv (canonicalFactor y) z = -((y : ℂ)^2*z/(1-(y : ℂ)*z)) := by
  have hf : (canonicalFactor y) = fun z : ℂ => (1-z*(y : ℂ))*Complex.exp (z*(y : ℂ)) := rfl
  rw [hf, logDeriv_fun_mul (f := fun z : ℂ => 1-z*(y : ℂ))
    (g := fun z : ℂ => Complex.exp (z*(y : ℂ))) z
    (by simpa [mul_comm] using hz) (Complex.exp_ne_zero _) (by fun_prop) (by fun_prop)]
  rw [logDeriv_apply, logDeriv_apply]
  have hl := ((hasDerivAt_id z).mul_const (y : ℂ)).const_sub 1
  have he := ((hasDerivAt_id z).mul_const (y : ℂ)).cexp
  simp only [id_eq] at hl he
  rw [hl.deriv, he.deriv]
  field_simp [hz, Complex.exp_ne_zero (z*(y : ℂ)),
    show 1-z*(y : ℂ) ≠ 0 by simpa [mul_comm] using hz]
  ring

private theorem canonicalProduct_logDeriv (g : E) {z : ℂ}
    (hz : OV.canonicalProduct (signedRoot g) z ≠ 0)
    (hden : ∀ i, 1-(signedRoot g i : ℂ)*z ≠ 0) :
    logDeriv (OV.canonicalProduct (signedRoot g)) z =
      -(∑' i, (signedRoot g i : ℂ)^2*z/(1-(signedRoot g i : ℂ)*z)) := by
  let P : ℕ → ℂ → ℂ := fun n z => ∏ i ∈ range n, canonicalFactor (signedRoot g i) z
  have hlim : TendstoLocallyUniformlyOn P (OV.canonicalProduct (signedRoot g)) atTop Set.univ :=
    OV.canonicalProduct_tendstoLocallyUniformlyOn (summable_signedRoot_sq g)
  have hent (n : ℕ) : Differentiable ℂ (P n) := by
    unfold P canonicalFactor
    fun_prop
  have hder := hlim.deriv (Eventually.of_forall fun n => (hent n).differentiableOn) isOpen_univ
  have hlog : Tendsto (fun n => logDeriv (P n) z) atTop
      (𝓝 (logDeriv (OV.canonicalProduct (signedRoot g)) z)) :=
    (hder.tendsto_at (Set.mem_univ z)).div (hlim.tendsto_at (Set.mem_univ z)) hz
  have hfin (n : ℕ) : logDeriv (P n) z =
      -(∑ i ∈ range n, (signedRoot g i : ℂ)^2*z/(1-(signedRoot g i : ℂ)*z)) := by
    rw [show P n = (fun z => ∏ i ∈ range n, canonicalFactor (signedRoot g i) z) from rfl,
      logDeriv_fun_prod]
    · simp_rw [canonicalFactor_logDeriv _ (hden _)]
      rw [Finset.sum_neg_distrib]
    · intro i _
      exact mul_ne_zero (by simpa [mul_comm] using hden i) (Complex.exp_ne_zero _)
    · intro i _
      unfold canonicalFactor
      fun_prop
  have hsum := (summable_signed_log_series g z).hasSum.tendsto_sum_nat.neg
  exact tendsto_nhds_unique hlog (hsum.congr fun n => (hfin n).symm)

/-- The signed logarithmic derivative (22), at every nonzero evaluation. -/
theorem signed_log_derivative (g : E) {z : ℂ} (hz : g.1.1 z ≠ 0) :
    deriv (g.1.1 : ℂ → ℂ) z / g.1.1 z =
      -(signedGamma g : ℂ)-(signedGaussian g : ℂ)*z -
        ∑' i, (signedRoot g i : ℂ)^2*z/(1-(signedRoot g i : ℂ)*z) := by
  let A : ℂ → ℂ := fun z => Complex.exp (-(signedGamma g : ℂ)*z-
    (signedGaussian g : ℂ)*z^2/2)
  have he : (g.1.1 : ℂ → ℂ) = fun z => A z * OV.canonicalProduct (signedRoot g) z :=
    funext (signed_eval g)
  have hp : OV.canonicalProduct (signedRoot g) z ≠ 0 := by
    intro hp
    apply hz
    simp only [he, hp, mul_zero]
  change logDeriv (g.1.1 : ℂ → ℂ) z = _
  rw [he, logDeriv_fun_mul (f := A) (g := OV.canonicalProduct (signedRoot g)) z
    (Complex.exp_ne_zero _) hp (by unfold A; fun_prop)
    ((OV.canonicalProduct_entire (summable_signedRoot_sq g)) z),
    canonicalProduct_logDeriv g hp (signed_denominator_ne_zero g hz)]
  have hd := ((((hasDerivAt_id z).const_mul (-(signedGamma g : ℂ))).fun_sub
    (((hasDerivAt_id z).pow 2).const_mul (signedGaussian g : ℂ) |>.div_const 2)).cexp)
  change deriv A z / A z + _ = _
  rw [show deriv A z = _ from hd.deriv]
  dsimp [A]
  field_simp [Complex.exp_ne_zero (-(signedGamma g : ℂ)*z-(signedGaussian g : ℂ)*z^2/2)]
  ring

private theorem signed_log_series_difference (g : E) {z w : ℂ}
    (hz : g.1.1 z ≠ 0) (hw : g.1.1 w ≠ 0) :
    (∑' i, (signedRoot g i : ℂ)^2*z/(1-(signedRoot g i : ℂ)*z)) -
      (∑' i, (signedRoot g i : ℂ)^2*w/(1-(signedRoot g i : ℂ)*w)) =
      (z-w)*∑' i, (signedRoot g i : ℂ)^2 /
        ((1-(signedRoot g i : ℂ)*z)*(1-(signedRoot g i : ℂ)*w)) := by
  rw [← (summable_signed_log_series g z).tsum_sub (summable_signed_log_series g w),
    ← tsum_mul_left]
  apply tsum_congr
  intro i
  field_simp [signed_denominator_ne_zero g hz i, signed_denominator_ne_zero g hw i]
  ring

/-- The exact covariance expansion (23), at distinct zero-free spectral points.
The assertion of continuous extension through zeros or the spectral diagonal is separate. -/
theorem QHP_eq_signed_series_off_diagonal (g : E) {z w : ℂ} (hzw : z ≠ w)
    (hz : g.1.1 z ≠ 0) (hw : g.1.1 w ≠ 0) :
    QHP g.1 z w = 2*z*w*g.1.1 z*g.1.1 w *
      ((signedGaussian g : ℂ)+∑' i, (signedRoot g i : ℂ)^2 /
        ((1-(signedRoot g i : ℂ)*z)*(1-(signedRoot g i : ℂ)*w))) := by
  have hd : deriv (g.1.1 : ℂ → ℂ) w / g.1.1 w -
      deriv (g.1.1 : ℂ → ℂ) z / g.1.1 z =
      (z-w)*((signedGaussian g : ℂ)+∑' i, (signedRoot g i : ℂ)^2 /
        ((1-(signedRoot g i : ℂ)*z)*(1-(signedRoot g i : ℂ)*w))) := by
    calc
      _ = (signedGaussian g : ℂ)*(z-w) +
          ((∑' i, (signedRoot g i : ℂ)^2*z/(1-(signedRoot g i : ℂ)*z)) -
          (∑' i, (signedRoot g i : ℂ)^2*w/(1-(signedRoot g i : ℂ)*w))) := by
        rw [signed_log_derivative g hw, signed_log_derivative g hz]
        ring
      _ = _ := by rw [signed_log_series_difference g hz hw]; ring
  have hn : g.1.1 z*deriv (g.1.1 : ℂ → ℂ) w -
      g.1.1 w*deriv (g.1.1 : ℂ → ℂ) z =
      g.1.1 z*g.1.1 w*((z-w)*((signedGaussian g : ℂ)+∑' i, (signedRoot g i : ℂ)^2 /
        ((1-(signedRoot g i : ℂ)*z)*(1-(signedRoot g i : ℂ)*w)))) := by
    rw [← hd]
    field_simp [hz, hw]
  rw [QHP, Q, covariationDensity, ite_eq_right hzw, hn]
  field_simp [sub_ne_zero.mpr hzw]

noncomputable def signedRootRemoved (g : E) (i : ℕ) : ℕ → ℝ :=
  Function.update (signedRoot g) i 0

private theorem summable_signedRootRemoved_sq (g : E) (i : ℕ) :
    Summable (fun j => signedRootRemoved g i j^2) := by
  have h := (summable_signedRoot_sq g).update i 0
  convert h using 1
  funext j
  by_cases hj : j = i <;> simp [signedRootRemoved, hj]

/-- The canonical product with one linear root factor removed, retaining its
exponential factor. This is entire, including at the removed root. -/
noncomputable def canonicalFactorRemoved (g : E) (i : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (-(signedGamma g : ℂ)*z-(signedGaussian g : ℂ)*z^2/2) *
    Complex.exp ((signedRoot g i : ℂ)*z) * OV.canonicalProduct (signedRootRemoved g i) z

theorem differentiable_canonicalFactorRemoved (g : E) (i : ℕ) :
    Differentiable ℂ (canonicalFactorRemoved g i) := by
  unfold canonicalFactorRemoved
  have he : Differentiable ℂ (fun z : ℂ =>
      Complex.exp (-(signedGamma g : ℂ)*z-(signedGaussian g : ℂ)*z^2/2) *
      Complex.exp ((signedRoot g i : ℂ)*z)) := by fun_prop
  exact he.mul (OV.canonicalProduct_entire (summable_signedRootRemoved_sq g i))

/-- Exact removal of one linear factor, valid even at zeros and with multiplicity. -/
theorem signed_eval_factor_removed (g : E) (i : ℕ) (z : ℂ) :
    g.1.1 z = (1-(signedRoot g i : ℂ)*z)*canonicalFactorRemoved g i z := by
  have hp := (OV.canonicalProduct_hasProdLocallyUniformlyOn
    (summable_signedRoot_sq g)).hasProd (Set.mem_univ z)
  have hr := (OV.canonicalProduct_hasProdLocallyUniformlyOn
    (summable_signedRootRemoved_sq g i)).hasProd (Set.mem_univ z)
  have he : (fun j => OV.factor (z*(signedRootRemoved g i j : ℂ))) =
      Function.update (fun j => OV.factor (z*(signedRoot g j : ℂ))) i 1 := by
    funext j
    by_cases hj : j = i <;> simp [signedRootRemoved, hj]
  rw [he] at hr
  have h := hp.update' i 1 hr
  simp only [mul_one] at h
  rw [signed_eval]
  change Complex.exp _ * OV.canonicalProduct (signedRoot g) z = _
  rw [h]
  unfold canonicalFactorRemoved OV.factor
  rw [mul_comm z (signedRoot g i : ℂ)]
  ring

/-- The Gaussian noise coefficient in (24). -/
noncomputable def signedGaussianNoise (g : E) (z : ℂ) : ℂ :=
  -(Real.sqrt (2*signedGaussian g) : ℂ)*z*g.1.1 z

/-- The particle coefficient in (24), on its zero-free domain.
This definition is totalised at its denominator; no pole-removal theorem is asserted. -/
noncomputable def signedParticleNoise (g : E) (i : ℕ) (z : ℂ) : ℂ :=
  (-(Real.sqrt 2 : ℂ)*(signedRoot g i : ℂ))*z*g.1.1 z/(1-(signedRoot g i : ℂ)*z)

/-- The entire extension of the particle noise coefficient, with the apparent pole removed. -/
noncomputable def signedParticleNoiseExtension (g : E) (i : ℕ) (z : ℂ) : ℂ :=
  (-(Real.sqrt 2 : ℂ)*(signedRoot g i : ℂ))*z*canonicalFactorRemoved g i z

theorem differentiable_signedParticleNoiseExtension (g : E) (i : ℕ) :
    Differentiable ℂ (signedParticleNoiseExtension g i) :=
  ((differentiable_const _).mul differentiable_id).mul (differentiable_canonicalFactorRemoved g i)

/-- The rational formula in (24) agrees with its entire extension wherever its
denominator is nonzero. -/
theorem signedParticleNoise_eq_extension (g : E) (i : ℕ) {z : ℂ}
    (hz : 1-(signedRoot g i : ℂ)*z ≠ 0) :
    signedParticleNoise g i z = signedParticleNoiseExtension g i z := by
  unfold signedParticleNoise signedParticleNoiseExtension
  rw [signed_eval_factor_removed g i z]
  field_simp [hz]

private theorem signedParticleNoise_product (g : E) (i : ℕ) (z w : ℂ) :
    signedParticleNoise g i z*signedParticleNoise g i w =
      (2*z*w*g.1.1 z*g.1.1 w) * ((signedRoot g i : ℂ)^2 /
        ((1-(signedRoot g i : ℂ)*z)*(1-(signedRoot g i : ℂ)*w))) := by
  have hs : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  simp only [signedParticleNoise, div_eq_mul_inv, mul_inv_rev]
  calc
    _ = (Real.sqrt 2 : ℂ)^2 * (2*z*w*g.1.1 z*g.1.1 w *
      ((signedRoot g i : ℂ)^2 * ((1-(signedRoot g i : ℂ)*w)⁻¹ *
        (1-(signedRoot g i : ℂ)*z)⁻¹)))/2 := by ring
    _ = _ := by rw [hs]; ring

theorem summable_signedParticleNoise_products (g : E) (z w : ℂ) :
    Summable (fun i => signedParticleNoise g i z*signedParticleNoise g i w) := by
  simp_rw [signedParticleNoise_product]
  exact (summable_signed_covariance_series g z w).mul_left _

/-- The noise factorisation (23)–(24) at distinct zero-free points. -/
theorem QHP_eq_signed_noise_series_off_diagonal (g : E) {z w : ℂ} (hzw : z ≠ w)
    (hz : g.1.1 z ≠ 0) (hw : g.1.1 w ≠ 0) :
    QHP g.1 z w = signedGaussianNoise g z*signedGaussianNoise g w +
      ∑' i, signedParticleNoise g i z*signedParticleNoise g i w := by
  have hq : (Real.sqrt (2*signedGaussian g) : ℂ)^2 = 2*(signedGaussian g : ℂ) := by
    exact_mod_cast Real.sq_sqrt (mul_nonneg (by norm_num) (signedGaussian_nonneg g))
  rw [QHP_eq_signed_series_off_diagonal g hzw hz hw]
  simp_rw [signedParticleNoise_product]
  rw [tsum_mul_left]
  unfold signedGaussianNoise
  calc
    _ = (Real.sqrt (2*signedGaussian g) : ℂ)^2*z*w*g.1.1 z*g.1.1 w +
      (2*z*w*g.1.1 z*g.1.1 w) * (∑' i, (signedRoot g i : ℂ)^2 /
        ((1-(signedRoot g i : ℂ)*z)*(1-(signedRoot g i : ℂ)*w))) := by rw [hq]; ring
    _ = _ := by ring

/-- On the zero-free domain, the series may equivalently use the genuine entire
particle coefficients with their poles removed. -/
theorem QHP_eq_signed_noiseExtension_series_off_diagonal (g : E) {z w : ℂ}
    (hzw : z ≠ w) (hz : g.1.1 z ≠ 0) (hw : g.1.1 w ≠ 0) :
    QHP g.1 z w = signedGaussianNoise g z*signedGaussianNoise g w +
      ∑' i, signedParticleNoiseExtension g i z*signedParticleNoiseExtension g i w := by
  rw [QHP_eq_signed_noise_series_off_diagonal g hzw hz hw]
  congr 1
  apply tsum_congr
  intro i
  rw [signedParticleNoise_eq_extension g i (signed_denominator_ne_zero g hz i),
    signedParticleNoise_eq_extension g i (signed_denominator_ne_zero g hw i)]

/-- The pole-removed covariance series is summable at every pair of spectral
points, including zeros and the diagonal; equality with `QHP` there is a further step. -/
theorem summable_signedParticleNoiseExtension_products (g : E) (z w : ℂ) :
    Summable (fun i => signedParticleNoiseExtension g i z*signedParticleNoiseExtension g i w) := by
  have hz : ∀ᶠ i in atTop, 1-(signedRoot g i : ℂ)*z ≠ 0 := by
    have h := (signed_inverse_denominator_tendsto g z).eventually_ne (by norm_num : (1 : ℂ) ≠ 0)
    filter_upwards [h] with i hi
    intro hzero
    apply hi
    rw [hzero, inv_zero]
  have hw : ∀ᶠ i in atTop, 1-(signedRoot g i : ℂ)*w ≠ 0 := by
    have h := (signed_inverse_denominator_tendsto g w).eventually_ne (by norm_num : (1 : ℂ) ≠ 0)
    filter_upwards [h] with i hi
    intro hzero
    apply hi
    rw [hzero, inv_zero]
  apply (summable_signedParticleNoise_products g z w).congr_cofinite
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hz, hw] with i hi hj
  rw [signedParticleNoise_eq_extension g i hi, signedParticleNoise_eq_extension g i hj]

/-- The actual Gaussian coefficient has the two-jet used for the size bracket. -/
theorem signedGaussianNoise_jet (g : E) :
    OV.Jet (signedGaussianNoise g) 0 (-(Real.sqrt (2*signedGaussian g) : ℂ))
      (2*(Real.sqrt (2*signedGaussian g) : ℂ)*(signedGamma g : ℂ)) := by
  have h := signed_particle_noise_jet g 0 (-(Real.sqrt (2*signedGaussian g) : ℂ))
  convert h using 1
  · funext z
    simp [signedGaussianNoise]
  · simp only [Complex.ofReal_zero]
    ring

/-- The actual particle coefficient has the two-jet used for the size bracket. -/
theorem signedParticleNoise_jet (g : E) (i : ℕ) :
    OV.Jet (signedParticleNoise g i) 0 (-(Real.sqrt 2 : ℂ)*(signedRoot g i : ℂ))
      (2*(Real.sqrt 2 : ℂ)*(signedRoot g i : ℂ)*
        ((signedGamma g : ℂ)-(signedRoot g i : ℂ))) := by
  convert signed_particle_noise_jet g (signedRoot g i)
    (-(Real.sqrt 2 : ℂ)*(signedRoot g i : ℂ)) using 1
  · rfl
  · ring

/-- The Gaussian coefficient of the size martingale, after the jet map
`R = 2Γ²-g''(0)`. -/
theorem signedGaussianNoise_size_coefficient (g : E) :
    4*(signedGamma g : ℂ)*(-deriv (signedGaussianNoise g) 0) -
      deriv₂ (signedGaussianNoise g) 0 =
      ((2*Real.sqrt (2*signedGaussian g)*signedGamma g : ℝ) : ℂ) := by
  rw [(signedGaussianNoise_jet g).first.deriv, deriv₂,
    (signedGaussianNoise_jet g).second.deriv]
  push_cast
  ring

/-- The particle coefficient of the size martingale. Its square is exactly
`8(Γy+y²)²`, as used in the existing checked scalar bound. -/
theorem signedParticleNoise_size_coefficient (g : E) (i : ℕ) :
    4*(signedGamma g : ℂ)*(-deriv (signedParticleNoise g i) 0) -
      deriv₂ (signedParticleNoise g i) 0 =
      ((2*Real.sqrt 2*(signedGamma g*signedRoot g i+signedRoot g i^2) : ℝ) : ℂ) := by
  rw [(signedParticleNoise_jet g i).first.deriv, deriv₂,
    (signedParticleNoise_jet g i).second.deriv]
  push_cast
  ring

/-- Pole removal preserves the two-jet at zero, so the entire coefficient has
precisely the same size-noise coefficient as the rational calculation. -/
theorem signedParticleNoiseExtension_jet (g : E) (i : ℕ) :
    OV.Jet (signedParticleNoiseExtension g i) 0
      (-(Real.sqrt 2 : ℂ)*(signedRoot g i : ℂ))
      (2*(Real.sqrt 2 : ℂ)*(signedRoot g i : ℂ)*
        ((signedGamma g : ℂ)-(signedRoot g i : ℂ))) := by
  have he : signedParticleNoiseExtension g i =ᶠ[𝓝 0] signedParticleNoise g i := by
    have hden : ∀ᶠ z : ℂ in 𝓝 0, 1-(signedRoot g i : ℂ)*z ≠ 0 :=
      (show Continuous (fun z : ℂ => 1-(signedRoot g i : ℂ)*z) by fun_prop).continuousAt.eventually_ne
        (by simp)
    filter_upwards [hden] with z hz
    exact (signedParticleNoise_eq_extension g i hz).symm
  have h := signedParticleNoise_jet g i
  exact ⟨he.eq_of_nhds.trans h.value, h.first.congr_of_eventuallyEq he,
    h.second.congr_of_eventuallyEq he.deriv⟩

theorem signedParticleNoiseExtension_size_coefficient (g : E) (i : ℕ) :
    4*(signedGamma g : ℂ)*(-deriv (signedParticleNoiseExtension g i) 0) -
      deriv₂ (signedParticleNoiseExtension g i) 0 =
      ((2*Real.sqrt 2*(signedGamma g*signedRoot g i+signedRoot g i^2) : ℝ) : ℂ) := by
  rw [(signedParticleNoiseExtension_jet g i).first.deriv, deriv₂,
    (signedParticleNoiseExtension_jet g i).second.deriv]
  push_cast
  ring

private theorem norm_inv_one_sub_le_two {u : ℂ} (hu : ‖u‖ ≤ 1/2) :
    1-u ≠ 0 ∧ ‖(1-u)⁻¹‖ ≤ 2 := by
  have hl : (1/2 : ℝ) ≤ ‖1-u‖ := by
    have h := norm_sub_norm_le (1 : ℂ) u
    norm_num at h
    linarith
  have hp : 0 < ‖1-u‖ := lt_of_lt_of_le (by norm_num) hl
  refine ⟨norm_pos_iff.mp hp, ?_⟩
  rw [norm_inv]
  have he : (2 : ℝ) = (1/2 : ℝ)⁻¹ := by norm_num
  rw [he]
  exact inv_anti₀ (by norm_num) hl

private theorem noise_series_compact_bound (g : E) {K : Set (ℂ × ℂ)} (hK : IsCompact K) :
    ∃ C : ℝ, ∀ᶠ i in atTop, ∀ p ∈ K,
      ‖signedParticleNoiseExtension g i p.1*signedParticleNoiseExtension g i p.2‖ ≤
        C*signedRoot g i^2 := by
  let H : ℂ × ℂ → ℝ := fun p => ‖p.1‖+‖p.2‖+‖g.1.1 p.1‖+‖g.1.1 p.2‖
  have hH : Continuous H := by dsimp [H]; fun_prop
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hH.continuousOn
  let B := max A 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hbound (p : ℂ × ℂ) (hp : p ∈ K) :
      ‖p.1‖ ≤ B ∧ ‖p.2‖ ≤ B ∧ ‖g.1.1 p.1‖ ≤ B ∧ ‖g.1.1 p.2‖ ≤ B := by
    have hb := hA p hp
    have hn : 0 ≤ H p := by dsimp [H]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hn] at hb
    have ha : A ≤ B := le_max_left _ _
    dsimp [H] at hb
    constructor
    · linarith [norm_nonneg p.2, norm_nonneg (g.1.1 p.1), norm_nonneg (g.1.1 p.2)]
    constructor
    · linarith [norm_nonneg p.1, norm_nonneg (g.1.1 p.1), norm_nonneg (g.1.1 p.2)]
    constructor <;> linarith [norm_nonneg p.1, norm_nonneg p.2,
      norm_nonneg (g.1.1 p.1), norm_nonneg (g.1.1 p.2)]
  have hsmall : ∀ᶠ i in atTop, |signedRoot g i| ≤ (2*B)⁻¹ :=
    (OV.tendsto_abs_of_summable_sq (summable_signedRoot_sq g)).eventually_le_const
      (inv_pos.mpr (by positivity))
  refine ⟨8*B^4, ?_⟩
  filter_upwards [hsmall] with i hi p hp
  obtain ⟨hz, hw, hgz, hgw⟩ := hbound p hp
  have hden (v : ℂ) (hv : ‖v‖ ≤ B) :
      1-(signedRoot g i : ℂ)*v ≠ 0 ∧ ‖(1-(signedRoot g i : ℂ)*v)⁻¹‖ ≤ 2 := by
    apply norm_inv_one_sub_le_two
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ (2*B)⁻¹*B := mul_le_mul hi hv (norm_nonneg _) (by positivity)
      _ = 1/2 := by field_simp
  obtain ⟨hzd, hzi⟩ := hden p.1 hz
  obtain ⟨hwd, hwi⟩ := hden p.2 hw
  rw [← signedParticleNoise_eq_extension g i hzd,
    ← signedParticleNoise_eq_extension g i hwd, signedParticleNoise_product]
  simp only [div_eq_mul_inv, mul_inv_rev, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  norm_num only [Complex.norm_ofNat]
  calc
    _ ≤ 2*B*B*B*B*(signedRoot g i^2*(2*2)) := by gcongr
    _ = _ := by ring

/-- The pole-removed covariance series converges locally uniformly in both
spectral variables, including through zeros and the diagonal. -/
theorem signed_noise_series_locally_uniform (g : E) :
    TendstoLocallyUniformlyOn
      (fun n (p : ℂ × ℂ) => ∑ i ∈ range n,
        signedParticleNoiseExtension g i p.1*signedParticleNoiseExtension g i p.2)
      (fun p => ∑' i, signedParticleNoiseExtension g i p.1*signedParticleNoiseExtension g i p.2)
      atTop Set.univ := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  intro K _ hK
  obtain ⟨C, hC⟩ := noise_series_compact_bound g hK
  exact tendstoUniformlyOn_tsum_nat_eventually ((summable_signedRoot_sq g).mul_left C) hC

theorem continuous_signed_noise_series (g : E) :
    Continuous (fun p : ℂ × ℂ =>
      ∑' i, signedParticleNoiseExtension g i p.1*signedParticleNoiseExtension g i p.2) := by
  rw [← continuousOn_univ]
  apply (signed_noise_series_locally_uniform g).continuousOn
  apply Frequently.of_forall
  intro n
  apply Continuous.continuousOn
  apply continuous_finsetSum
  intro i _
  exact (((differentiable_signedParticleNoiseExtension g i).continuous.comp continuous_fst).mul
    ((differentiable_signedParticleNoiseExtension g i).continuous.comp continuous_snd))

private theorem dense_signed_nonzero (g : E) : Dense {z : ℂ | g.1.1 z ≠ 0} := by
  apply dense_iff_inter_open.mpr
  intro U hU hUne
  by_contra hn
  obtain ⟨z, hz⟩ := hUne
  have he : (g.1.1 : ℂ → ℂ) =ᶠ[𝓝 z] 0 := by
    filter_upwards [hU.mem_nhds hz] with w hw
    by_contra hne
    exact hn ⟨w, hw, hne⟩
  have ha : AnalyticOnNhd ℂ (g.1.1 : ℂ → ℂ) Set.univ := fun z _ => g.1.2.analyticAt z
  have hall := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ z) he
  have hzero := hall (Set.mem_univ (0 : ℂ))
  simp at hzero

/-- The full noise factorisation (23)–(24), now with the removable poles and
spectral diagonal included. Local uniform convergence justifies the extension. -/
theorem QHP_eq_signed_noiseExtension_series (g : E) (z w : ℂ) :
    QHP g.1 z w = signedGaussianNoise g z*signedGaussianNoise g w +
      ∑' i, signedParticleNoiseExtension g i z*signedParticleNoiseExtension g i w := by
  let A : ℂ × ℂ → ℂ := fun p => QHP g.1 p.1 p.2
  let B : ℂ × ℂ → ℂ := fun p => signedGaussianNoise g p.1*signedGaussianNoise g p.2 +
    ∑' i, signedParticleNoiseExtension g i p.1*signedParticleNoiseExtension g i p.2
  have hA : Continuous A := by
    exact continuous_const.mul (GLNSpde.continuous_covariationDensity_entire.comp
      (continuous_const.prodMk continuous_id))
  have hg : Continuous (signedGaussianNoise g) := by unfold signedGaussianNoise; fun_prop
  have hB : Continuous B :=
    ((hg.comp continuous_fst).mul (hg.comp continuous_snd)).add (continuous_signed_noise_series g)
  have hfree (z : ℂ) (hz : g.1.1 z ≠ 0) (w : ℂ) : A (z,w) = B (z,w) := by
    have heq : (fun w => A (z,w)) = fun w => B (z,w) := by
      apply Continuous.ext_on ((dense_signed_nonzero g).sdiff_singleton z)
        (hA.comp (continuous_const.prodMk continuous_id))
        (hB.comp (continuous_const.prodMk continuous_id))
      intro w hw
      exact QHP_eq_signed_noiseExtension_series_off_diagonal g (Ne.symm hw.2) hz hw.1
    exact congrFun heq w
  have heq : (fun z => A (z,w)) = fun z => B (z,w) := by
    apply Continuous.ext_on (dense_signed_nonzero g)
      (hA.comp (continuous_id.prodMk continuous_const))
      (hB.comp (continuous_id.prodMk continuous_const))
    intro z hz
    exact hfree z hz w
  exact congrFun heq z

/-- The unconditional finite-subset version of joint normal convergence. -/
theorem signed_noise_series_finset_locally_uniform (g : E) :
    TendstoLocallyUniformlyOn
      (fun (s : Finset ℕ) (p : ℂ × ℂ) => ∑ i ∈ s,
        signedParticleNoiseExtension g i p.1*signedParticleNoiseExtension g i p.2)
      (fun p => ∑' i, signedParticleNoiseExtension g i p.1*signedParticleNoiseExtension g i p.2)
      atTop Set.univ := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  intro K _ hK
  obtain ⟨C, hC⟩ := noise_series_compact_bound g hK
  exact tendstoUniformlyOn_tsum_of_cofinite_eventually ((summable_signedRoot_sq g).mul_left C)
    (Nat.cofinite_eq_atTop ▸ hC)

private theorem differentiable_noise_partial_sum (g : E) (z : ℂ) (s : Finset ℕ) :
    Differentiable ℂ (fun w => ∑ i ∈ s,
      signedParticleNoiseExtension g i z*signedParticleNoiseExtension g i w) := by
  apply Differentiable.fun_sum
  intro i _
  exact (differentiable_const _).mul (differentiable_signedParticleNoiseExtension g i)

private theorem noise_partial_sum_deriv (g : E) (z : ℂ) (s : Finset ℕ) :
    deriv (fun w => ∑ i ∈ s,
      signedParticleNoiseExtension g i z*signedParticleNoiseExtension g i w) =
      fun w => ∑ i ∈ s, signedParticleNoiseExtension g i z*
        deriv (signedParticleNoiseExtension g i) w := by
  funext w
  rw [deriv_fun_sum (A := fun i w =>
    signedParticleNoiseExtension g i z*signedParticleNoiseExtension g i w) (fun i _ =>
    ((differentiable_signedParticleNoiseExtension g i).const_mul _ w))]
  apply sum_congr rfl
  intro i _
  exact deriv_const_mul_field _

/-- First right-variable differentiation passes through the entire covariance
series at zero; `HasSum` records unconditional convergence of the coefficient series. -/
theorem hasSum_signed_noise_right_first (g : E) (z : ℂ) :
    HasSum (fun i => signedParticleNoiseExtension g i z*
      deriv (signedParticleNoiseExtension g i) 0)
      (deriv (fun w => ∑' i,
        signedParticleNoiseExtension g i z*signedParticleNoiseExtension g i w) 0) := by
  have hl := (signed_noise_series_finset_locally_uniform g).comp (t := Set.univ) (fun w => (z,w))
    (fun _ _ => Set.mem_univ _) (continuous_const.prodMk continuous_id).continuousOn
  have hd := hl.deriv (Eventually.of_forall fun s =>
    (differentiable_noise_partial_sum g z s).differentiableOn) isOpen_univ
  rw [HasSum]
  convert! hd.tendsto_at (Set.mem_univ (0 : ℂ)) using 1
  funext s
  exact (congrFun (noise_partial_sum_deriv g z s) 0).symm

/-- Second right-variable differentiation also passes through the entire
covariance series at zero. -/
theorem hasSum_signed_noise_right_second (g : E) (z : ℂ) :
    HasSum (fun i => signedParticleNoiseExtension g i z*
      deriv₂ (signedParticleNoiseExtension g i) 0)
      (deriv₂ (fun w => ∑' i,
        signedParticleNoiseExtension g i z*signedParticleNoiseExtension g i w) 0) := by
  have hl := (signed_noise_series_finset_locally_uniform g).comp (t := Set.univ) (fun w => (z,w))
    (fun _ _ => Set.mem_univ _) (continuous_const.prodMk continuous_id).continuousOn
  have hd := hl.deriv (Eventually.of_forall fun s =>
    (differentiable_noise_partial_sum g z s).differentiableOn) isOpen_univ
  have h₂ := hd.deriv (Eventually.of_forall fun s =>
    (differentiable_noise_partial_sum g z s).deriv.differentiableOn) isOpen_univ
  rw [HasSum]
  convert! h₂.tendsto_at (Set.mem_univ (0 : ℂ)) using 1
  funext s
  change (∑ i ∈ s, _) = deriv (deriv (fun w => ∑ i ∈ s,
    signedParticleNoiseExtension g i z*signedParticleNoiseExtension g i w)) 0
  rw [noise_partial_sum_deriv]
  rw [deriv_fun_sum (A := fun i w => signedParticleNoiseExtension g i z*
    deriv (signedParticleNoiseExtension g i) w) (fun i _ =>
    ((differentiable_signedParticleNoiseExtension g i).deriv.const_mul _ 0))]
  apply sum_congr rfl
  intro i _
  exact (deriv_const_mul_field _).symm

/-- `false` selects the first derivative and `true` the second, both at zero. -/
noncomputable def spectralZeroJet (second : Bool) (f : ℂ → ℂ) : ℂ :=
  if second then deriv₂ f 0 else deriv f 0

/-- The first or second zero-jet of an entire particle noise coefficient. -/
noncomputable def signedNoiseJetCoeff (g : E) (second : Bool) (i : ℕ) : ℂ :=
  spectralZeroJet second (signedParticleNoiseExtension g i)

private noncomputable def noiseJetWeight (g : E) (a : ℂ) (second : Bool) (i : ℕ) : ℂ :=
  (if second then 2*((signedRoot g i : ℂ)-(signedGamma g : ℂ)) else 1) *
    (1-(signedRoot g i : ℂ)*a)/(a*g.1.1 a)

private theorem noiseJetCoeff_eq_weight (g : E) {a : ℂ} (ha : a ≠ 0)
    (hga : g.1.1 a ≠ 0) (second : Bool) (i : ℕ) :
    signedNoiseJetCoeff g second i = noiseJetWeight g a second i*signedParticleNoiseExtension g i a := by
  have hden := signed_denominator_ne_zero g hga i
  cases second
  · change deriv (signedParticleNoiseExtension g i) 0 = _
    rw [(signedParticleNoiseExtension_jet g i).first.deriv,
      ← signedParticleNoise_eq_extension g i hden]
    unfold noiseJetWeight signedParticleNoise
    simp only [Bool.false_eq_true, ite_false]
    field_simp [ha, hga, hden]
  · change deriv₂ (signedParticleNoiseExtension g i) 0 = _
    rw [deriv₂, (signedParticleNoiseExtension_jet g i).second.deriv,
      ← signedParticleNoise_eq_extension g i hden]
    unfold noiseJetWeight signedParticleNoise
    simp only [ite_true]
    field_simp [ha, hga, hden]
    ring

private theorem noiseJetWeight_bounded (g : E) (a : ℂ) (second : Bool) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ i in atTop, ‖noiseJetWeight g a second i‖ ≤ D := by
  have hy := Complex.continuous_ofReal.continuousAt.tendsto.comp (signedRoot_tendsto_zero g)
  have hone : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1) := tendsto_const_nhds
  have ht : ∃ c : ℂ, Tendsto (noiseJetWeight g a second) atTop (𝓝 c) := by
    cases second
    · refine ⟨1/(a*g.1.1 a), ?_⟩
      unfold noiseJetWeight
      simpa using (hone.sub (hy.mul_const a)).div_const (a*g.1.1 a)
    · refine ⟨(-2*(signedGamma g : ℂ))/(a*g.1.1 a), ?_⟩
      unfold noiseJetWeight
      simpa using (((hy.sub_const (signedGamma g : ℂ)).const_mul 2).mul
        (hone.sub (hy.mul_const a))).div_const (a*g.1.1 a)
  obtain ⟨c, hc⟩ := ht
  exact ⟨‖c‖+1, by positivity, hc.norm.eventually_le_const (by linarith)⟩

private theorem weighted_noise_series_locally_uniform (g : E) (a : ℂ) (c : ℕ → ℂ)
    (hc : ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ i in atTop, ‖c i‖ ≤ D) :
    TendstoLocallyUniformlyOn
      (fun (s : Finset ℕ) z => ∑ i ∈ s,
        signedParticleNoiseExtension g i z*(c i*signedParticleNoiseExtension g i a))
      (fun z => ∑' i, signedParticleNoiseExtension g i z*(c i*signedParticleNoiseExtension g i a))
      atTop Set.univ := by
  obtain ⟨D, hD, hc⟩ := hc
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  intro K _ hK
  have hKa : IsCompact ((fun z : ℂ => (z,a)) '' K) :=
    hK.image (continuous_id.prodMk continuous_const)
  obtain ⟨C, hC⟩ := noise_series_compact_bound g hKa
  apply tendstoUniformlyOn_tsum_of_cofinite_eventually ((summable_signedRoot_sq g).mul_left (D*C))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hc, hC] with i hi hbi z hz
  have hb := hbi (z,a) ⟨z,hz,rfl⟩
  calc
    _ = ‖c i‖*‖signedParticleNoiseExtension g i z*signedParticleNoiseExtension g i a‖ := by
      rw [← norm_mul]
      congr 1
      ring
    _ ≤ D*(C*signedRoot g i^2) := mul_le_mul hi hb (norm_nonneg _) hD
    _ = _ := by ring

/-- Normal convergence also holds after applying either zero-jet in one variable. -/
theorem signed_noise_jet_series_locally_uniform (g : E) (second : Bool) :
    TendstoLocallyUniformlyOn
      (fun (s : Finset ℕ) z => ∑ i ∈ s,
        signedParticleNoiseExtension g i z*signedNoiseJetCoeff g second i)
      (fun z => ∑' i, signedParticleNoiseExtension g i z*signedNoiseJetCoeff g second i)
      atTop Set.univ := by
  obtain ⟨a, ha⟩ := ((dense_signed_nonzero g).sdiff_singleton 0).nonempty
  have hga : g.1.1 a ≠ 0 := ha.1
  have ha0 : a ≠ 0 := ha.2
  have h := weighted_noise_series_locally_uniform g a (noiseJetWeight g a second)
    (noiseJetWeight_bounded g a second)
  simpa only [← noiseJetCoeff_eq_weight g ha0 hga second] using h

private theorem differentiable_noise_jet_partial_sum (g : E) (col : Bool) (s : Finset ℕ) :
    Differentiable ℂ (fun z => ∑ i ∈ s,
      signedParticleNoiseExtension g i z*signedNoiseJetCoeff g col i) := by
  apply Differentiable.fun_sum
  intro i _
  exact (differentiable_signedParticleNoiseExtension g i).mul_const _

private theorem noise_jet_partial_sum_deriv (g : E) (col : Bool) (s : Finset ℕ) :
    deriv (fun z => ∑ i ∈ s, signedParticleNoiseExtension g i z*signedNoiseJetCoeff g col i) =
      fun z => ∑ i ∈ s, deriv (signedParticleNoiseExtension g i) z*signedNoiseJetCoeff g col i := by
  funext z
  rw [deriv_fun_sum (A := fun i z => signedParticleNoiseExtension g i z*signedNoiseJetCoeff g col i)
    (fun i _ => (differentiable_signedParticleNoiseExtension g i).mul_const _ z)]
  apply sum_congr rfl
  intro i _
  exact deriv_mul_const_field _

/-- Each entry of the particle-noise derivative matrix is an unconditionally
convergent series, obtained by differentiating the normally convergent series. -/
theorem hasSum_signed_noise_jet_matrix (g : E) (row col : Bool) :
    HasSum (fun i => signedNoiseJetCoeff g row i*signedNoiseJetCoeff g col i)
      (spectralZeroJet row (fun z => ∑' i,
        signedParticleNoiseExtension g i z*signedNoiseJetCoeff g col i)) := by
  have hl := signed_noise_jet_series_locally_uniform g col
  have hd := hl.deriv (Eventually.of_forall fun s =>
    (differentiable_noise_jet_partial_sum g col s).differentiableOn) isOpen_univ
  cases row
  · change HasSum (fun i => deriv (signedParticleNoiseExtension g i) 0*signedNoiseJetCoeff g col i) _
    rw [HasSum]
    convert! hd.tendsto_at (Set.mem_univ (0 : ℂ)) using 1
    funext s
    exact (congrFun (noise_jet_partial_sum_deriv g col s) 0).symm
  · have h₂ := hd.deriv (Eventually.of_forall fun s =>
      (differentiable_noise_jet_partial_sum g col s).deriv.differentiableOn) isOpen_univ
    change HasSum (fun i => deriv₂ (signedParticleNoiseExtension g i) 0*signedNoiseJetCoeff g col i) _
    rw [HasSum]
    convert! h₂.tendsto_at (Set.mem_univ (0 : ℂ)) using 1
    funext s
    change (∑ i ∈ s, _) = deriv (deriv (fun z => ∑ i ∈ s,
      signedParticleNoiseExtension g i z*signedNoiseJetCoeff g col i)) 0
    rw [noise_jet_partial_sum_deriv]
    rw [deriv_fun_sum (A := fun i z => deriv (signedParticleNoiseExtension g i) z*signedNoiseJetCoeff g col i)
      (fun i _ => (differentiable_signedParticleNoiseExtension g i).deriv.mul_const _ 0)]
    apply sum_congr rfl
    intro i _
    exact (deriv_mul_const_field _).symm

/-- The right-variable zero-jet of the entire covariance series. -/
theorem signed_noise_right_zeroJet (g : E) (col : Bool) (z : ℂ) :
    spectralZeroJet col (fun w => ∑' i,
      signedParticleNoiseExtension g i z*signedParticleNoiseExtension g i w) =
      ∑' i, signedParticleNoiseExtension g i z*signedNoiseJetCoeff g col i := by
  cases col
  · exact (hasSum_signed_noise_right_first g z).tsum_eq.symm
  · exact (hasSum_signed_noise_right_second g z).tsum_eq.symm

/-- The exact four entries `∂z^k∂w^ℓ`, `k,ℓ ∈ {1,2}`, of the covariance
series at zero. This is the deterministic derivative interchange needed in (27). -/
theorem signed_noise_mixed_zeroJet (g : E) (row col : Bool) :
    spectralZeroJet row (fun z => spectralZeroJet col (fun w => ∑' i,
      signedParticleNoiseExtension g i z*signedParticleNoiseExtension g i w)) =
      ∑' i, signedNoiseJetCoeff g row i*signedNoiseJetCoeff g col i := by
  have he : (fun z => spectralZeroJet col (fun w => ∑' i,
      signedParticleNoiseExtension g i z*signedParticleNoiseExtension g i w)) =
      fun z => ∑' i, signedParticleNoiseExtension g i z*signedNoiseJetCoeff g col i :=
    funext (signed_noise_right_zeroJet g col)
  rw [he]
  exact (hasSum_signed_noise_jet_matrix g row col).tsum_eq.symm

private theorem spectralZeroJet_add (second : Bool) (f h : ℂ → ℂ)
    (hf : Differentiable ℂ f) (hh : Differentiable ℂ h) :
    spectralZeroJet second (fun z => f z+h z) = spectralZeroJet second f+spectralZeroJet second h := by
  cases second
  · exact deriv_fun_add (hf 0) (hh 0)
  · change deriv (deriv (fun z => f z+h z)) 0 = deriv (deriv f) 0+deriv (deriv h) 0
    rw [show deriv (fun z => f z+h z) = fun z => deriv f z+deriv h z from
      funext fun z => deriv_fun_add (hf z) (hh z)]
    exact deriv_fun_add (hf.deriv 0) (hh.deriv 0)

private theorem spectralZeroJet_const_mul (second : Bool) (c : ℂ) (f : ℂ → ℂ) :
    spectralZeroJet second (fun z => c*f z) = c*spectralZeroJet second f := by
  cases second
  · exact deriv_const_mul_field _
  · change deriv (deriv (fun z => c*f z)) 0 = c*deriv (deriv f) 0
    rw [deriv_const_mul_field', deriv_const_mul_field]

private theorem spectralZeroJet_mul_const (second : Bool) (f : ℂ → ℂ) (c : ℂ) :
    spectralZeroJet second (fun z => f z*c) = spectralZeroJet second f*c := by
  simpa only [mul_comm] using spectralZeroJet_const_mul second c f

private theorem differentiable_noise_series_right (g : E) (z : ℂ) :
    Differentiable ℂ (fun w => ∑' i,
      signedParticleNoiseExtension g i z*signedParticleNoiseExtension g i w) := by
  have hl := (signed_noise_series_finset_locally_uniform g).comp (t := Set.univ) (fun w => (z,w))
    (fun _ _ => Set.mem_univ _) (continuous_const.prodMk continuous_id).continuousOn
  rw [← differentiableOn_univ]
  exact hl.differentiableOn (Eventually.of_forall fun s =>
    (differentiable_noise_partial_sum g z s).differentiableOn) isOpen_univ

private theorem differentiable_noise_jet_series (g : E) (col : Bool) :
    Differentiable ℂ (fun z => ∑' i,
      signedParticleNoiseExtension g i z*signedNoiseJetCoeff g col i) := by
  rw [← differentiableOn_univ]
  exact (signed_noise_jet_series_locally_uniform g col).differentiableOn
    (Eventually.of_forall fun s => (differentiable_noise_jet_partial_sum g col s).differentiableOn)
    isOpen_univ

/-- The complete first/second derivative matrix of the HP covariance at zero,
including the Gaussian term and the unconditionally convergent particle series. -/
theorem QHP_mixed_zeroJet (g : E) (row col : Bool) :
    spectralZeroJet row (fun z => spectralZeroJet col (fun w => QHP g.1 z w)) =
      spectralZeroJet row (signedGaussianNoise g)*spectralZeroJet col (signedGaussianNoise g) +
        ∑' i, signedNoiseJetCoeff g row i*signedNoiseJetCoeff g col i := by
  have hg : Differentiable ℂ (signedGaussianNoise g) :=
    ((differentiable_const _).mul differentiable_id).mul g.1.2
  have he : (fun z => spectralZeroJet col (fun w => QHP g.1 z w)) = fun z =>
      signedGaussianNoise g z*spectralZeroJet col (signedGaussianNoise g) +
        ∑' i, signedParticleNoiseExtension g i z*signedNoiseJetCoeff g col i := by
    funext z
    rw [show (fun w => QHP g.1 z w) = fun w => signedGaussianNoise g z*signedGaussianNoise g w +
      ∑' i, signedParticleNoiseExtension g i z*signedParticleNoiseExtension g i w from
      funext (QHP_eq_signed_noiseExtension_series g z)]
    rw [spectralZeroJet_add col _ _ (hg.const_mul _) (differentiable_noise_series_right g z),
      spectralZeroJet_const_mul, signed_noise_right_zeroJet]
  rw [he, spectralZeroJet_add row _ _ (hg.mul_const _) (differentiable_noise_jet_series g col),
    spectralZeroJet_mul_const, ← (hasSum_signed_noise_jet_matrix g row col).tsum_eq]

/-- The derivative-matrix contraction for the noise of `R = 2Γ²-g''(0)`.
This is a deterministic density; its identification with a stochastic bracket
uses the differentiated martingale identities and Itô's formula. -/
noncomputable def signedSizeCovarianceCoefficient (g : E) : ℂ :=
  let M := fun r c => spectralZeroJet r (fun z => spectralZeroJet c (fun w => QHP g.1 z w))
  16*(signedGamma g : ℂ)^2*M false false +
    4*(signedGamma g : ℂ)*(M false true+M true false)+M true true

private theorem square_contraction_tsum (γ A B : ℂ) (d q : ℕ → ℂ)
    (hdd : Summable (fun i => d i*d i)) (hdq : Summable (fun i => d i*q i))
    (hqd : Summable (fun i => q i*d i)) (hqq : Summable (fun i => q i*q i)) :
    16*γ^2*(A*A+∑' i, d i*d i) +
      4*γ*((A*B+∑' i, d i*q i)+(B*A+∑' i, q i*d i)) + (B*B+∑' i, q i*q i) =
      (-4*γ*A-B)^2+∑' i, (-4*γ*d i-q i)^2 := by
  have hA := hdd.mul_left (16*γ^2)
  have hB := (hdq.add hqd).mul_left (4*γ)
  have he : (∑' i, (-4*γ*d i-q i)^2) =
      16*γ^2*(∑' i, d i*d i)+4*γ*((∑' i, d i*q i)+(∑' i, q i*d i))+(∑' i, q i*q i) := by
    calc
      _ = ∑' i, (((16*γ^2)*(d i*d i)+(4*γ)*(d i*q i+q i*d i))+(q i*q i)) := by
        apply tsum_congr
        intro i
        ring
      _ = _ := by
        rw [(hA.add hB).tsum_add hqq, hA.tsum_add hB, tsum_mul_left, tsum_mul_left,
          hdq.tsum_add hqd]
  rw [he]
  ring

/-- Exact deterministic bracket density from the proof of (27), now linked to
the derivatives of the actual covariance kernel. -/
theorem signedSizeCovarianceCoefficient_eq (g : E) :
    signedSizeCovarianceCoefficient g =
      ((8*signedGaussian g*signedGamma g^2 +
        8*∑' i, (signedGamma g*signedRoot g i+signedRoot g i^2)^2 : ℝ) : ℂ) := by
  let γ : ℂ := (signedGamma g : ℂ)
  let A := spectralZeroJet false (signedGaussianNoise g)
  let B := spectralZeroJet true (signedGaussianNoise g)
  let d := signedNoiseJetCoeff g false
  let q := signedNoiseJetCoeff g true
  have hdd := (hasSum_signed_noise_jet_matrix g false false).summable
  have hdq := (hasSum_signed_noise_jet_matrix g false true).summable
  have hqd := (hasSum_signed_noise_jet_matrix g true false).summable
  have hqq := (hasSum_signed_noise_jet_matrix g true true).summable
  have he : signedSizeCovarianceCoefficient g = (-4*γ*A-B)^2+∑' i, (-4*γ*d i-q i)^2 := by
    unfold signedSizeCovarianceCoefficient
    simp only [QHP_mixed_zeroJet]
    exact square_contraction_tsum γ A B d q hdd hdq hqd hqq
  have hG : -4*γ*A-B = ((2*Real.sqrt (2*signedGaussian g)*signedGamma g : ℝ) : ℂ) := by
    have h := signedGaussianNoise_size_coefficient g
    change 4*γ*(-A)-B = _ at h
    simpa only [mul_neg, neg_mul] using h
  have hP (i : ℕ) : -4*γ*d i-q i =
      ((2*Real.sqrt 2*(signedGamma g*signedRoot g i+signedRoot g i^2) : ℝ) : ℂ) := by
    have h := signedParticleNoiseExtension_size_coefficient g i
    change 4*γ*(-d i)-q i = _ at h
    simpa only [mul_neg, neg_mul] using h
  have hGs : (-4*γ*A-B)^2 = ((8*signedGaussian g*signedGamma g^2 : ℝ) : ℂ) := by
    rw [hG, ← Complex.ofReal_pow]
    congr 1
    convert signedSize_gaussian_variance_coefficient g using 1; ring
  have hPs (i : ℕ) : (-4*γ*d i-q i)^2 =
      ((8*(signedGamma g*signedRoot g i+signedRoot g i^2)^2 : ℝ) : ℂ) := by
    rw [hP, ← Complex.ofReal_pow]
    congr 1
    convert signedSize_particle_variance_coefficient g i using 1; ring
  rw [he, hGs]
  simp_rw [hPs]
  rw [← Complex.ofReal_tsum, tsum_mul_left, ← Complex.ofReal_add]

/-- The deterministic covariance contraction satisfies precisely the bound (27). -/
theorem signedSizeCovarianceCoefficient_re_le (g : E) :
    (signedSizeCovarianceCoefficient g).re ≤ 16*(signedGamma g^2+signedDelta g)^2 := by
  rw [signedSizeCovarianceCoefficient_eq, Complex.ofReal_re]
  exact signedSize_variance_coefficient_le g

end LaguerrePolyaEvolutions
