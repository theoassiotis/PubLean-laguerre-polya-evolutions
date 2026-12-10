module

public import LaguerrePolyaEvolutions.CanonicalCoordinates
public import GLNSpde.Entire.Covariation
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Deterministic coefficient identities in Lemma 2.4 of Assiotis–Li,
arXiv:2611.08073v1. Differentiation of evaluation local martingales and
Itô's formula are separate stochastic inputs; this file proves their algebraic
coefficients on the signed entire-function carrier. -/

@[expose] public section

open Filter
open scoped Topology

namespace LaguerrePolyaEvolutions

open GLNSpde.Draft

@[simp] theorem signed_value_zero (g : E) : g.1.1 0 = 1 := (signed_jet g).value

@[simp] theorem signed_deriv_zero (g : E) :
    deriv (g.1.1 : ℂ → ℂ) 0 = -(signedGamma g : ℂ) := (signed_jet g).first.deriv

@[simp] theorem signed_deriv₂_zero (g : E) :
    deriv₂ (g.1.1 : ℂ → ℂ) 0 = (signedGamma g : ℂ)^2 - (signedDelta g : ℂ) :=
  (signed_jet g).second.deriv

private theorem entire_jet (f : Entire) :
    OV.Jet (f.1 : ℂ → ℂ) (f.1 0) (deriv (f.1 : ℂ → ℂ) 0)
      (deriv₂ (f.1 : ℂ → ℂ) 0) :=
  ⟨rfl, (f.2 0).hasDerivAt, (f.2.deriv 0).hasDerivAt⟩

private theorem jet_sub {f h : ℂ → ℂ} {v d q w e r : ℂ}
    (hf : OV.Jet f v d q) (hh : OV.Jet h w e r)
    (hfe : Differentiable ℂ f) (hhe : Differentiable ℂ h) :
    OV.Jet (fun z => f z - h z) (v-w) (d-e) (q-r) := by
  refine ⟨by simp [hf.value, hh.value], hf.first.fun_sub hh.first, ?_⟩
  have heq : deriv (fun z => f z - h z) = fun z => deriv f z - deriv h z :=
    funext fun z => deriv_fun_sub (hfe z) (hhe z)
  rw [heq]
  exact hf.second.fun_sub hh.second

private theorem jet_const_mul {f : ℂ → ℂ} {v d q : ℂ}
    (hf : OV.Jet f v d q) (c : ℂ) :
    OV.Jet (fun z => c * f z) (c*v) (c*d) (c*q) := by
  refine ⟨by rw [hf.value], hf.first.const_mul c, ?_⟩
  rw [deriv_const_mul_field']
  exact hf.second.const_mul c

private theorem jet_id : OV.Jet (fun z : ℂ => z) 0 1 0 :=
  ⟨rfl, hasDerivAt_id 0, by simpa using hasDerivAt_const (0 : ℂ) (1 : ℂ)⟩

private theorem jet_quadratic (b : ℂ) :
    OV.Jet (fun z : ℂ => 2*b*z + z^2) 0 (2*b) 2 := by
  have hd (z : ℂ) : HasDerivAt (fun z : ℂ => 2*b*z + z^2) (2*b+2*z) z := by
    convert ((hasDerivAt_id z).const_mul (2*b)).fun_add ((hasDerivAt_id z).pow 2) using 1 <;> simp
  refine ⟨by simp, by simpa using hd 0, ?_⟩
  rw [show deriv (fun z : ℂ => 2*b*z + z^2) = fun z => 2*b+2*z from
    funext fun z => (hd z).deriv]
  simpa using ((hasDerivAt_id (0 : ℂ)).const_mul 2).const_add (2*b)

private theorem jet_mul_local {f h : ℂ → ℂ} {v d q w e r : ℂ}
    (hf : OV.Jet f v d q) (hh : OV.Jet h w e r)
    (he : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ f z ∧ DifferentiableAt ℂ h z) :
    OV.Jet (fun z => f z*h z) (v*w) (d*w+v*e) (q*w+2*d*e+v*r) := by
  refine ⟨by rw [hf.value, hh.value], ?_, ?_⟩
  · simpa only [hf.value, hh.value] using hf.first.fun_mul hh.first
  · have hd : deriv (fun z => f z*h z) =ᶠ[𝓝 0]
        (fun z => deriv f z*h z+f z*deriv h z) := by
      filter_upwards [he] with z hz
      exact deriv_fun_mul hz.1 hz.2
    have h₂ := ((hf.second.fun_mul hh.first).fun_add
      (hf.first.fun_mul hh.second)).congr_of_eventuallyEq hd
    convert h₂ using 1
    rw [hf.value, hh.value, hf.first.deriv, hh.first.deriv]
    ring

private theorem jet_inverse_linear (y : ℂ) :
    OV.Jet (fun z : ℂ => (1-y*z)⁻¹) 1 y (2*y^2) := by
  have hd (z : ℂ) (hz : 1-y*z ≠ 0) :
      HasDerivAt (fun z : ℂ => (1-y*z)⁻¹) (y/(1-y*z)^2) z := by
    convert (((hasDerivAt_id z).const_mul y).const_sub 1).inv hz using 1
    · rfl
    · simp
  have hlocal : ∀ᶠ z : ℂ in 𝓝 0, 1-y*z ≠ 0 := by
    exact (show Continuous (fun z : ℂ => 1-y*z) by fun_prop).continuousAt.eventually_ne (by simp)
  refine ⟨by simp, by simpa using hd 0 (by simp), ?_⟩
  have he : deriv (fun z : ℂ => (1-y*z)⁻¹) =ᶠ[𝓝 0]
      (fun z : ℂ => y/(1-y*z)^2) := by
    filter_upwards [hlocal] with z hz
    exact (hd z hz).deriv
  have h₂ := ((hasDerivAt_const (0 : ℂ) y).div
    ((((hasDerivAt_id (0 : ℂ)).const_mul y).const_sub 1).pow 2) (by simp)).congr_of_eventuallyEq he
  convert h₂ using 1
  simp
  ring

/-- The two-jet of one rational particle noise factor at zero. Its possible
pole away from zero is irrelevant to this local statement. -/
theorem signed_particle_factor_jet (g : E) (y : ℝ) :
    OV.Jet (fun z : ℂ => z*g.1.1 z/(1-(y : ℂ)*z)) 0 1
      (2*((y : ℂ)-(signedGamma g : ℂ))) := by
  have h₁ := jet_id.mul (signed_jet g) differentiable_id g.1.2
  have hlocal : ∀ᶠ z : ℂ in 𝓝 0, 1-(y : ℂ)*z ≠ 0 :=
    (show Continuous (fun z : ℂ => 1-(y : ℂ)*z) by fun_prop).continuousAt.eventually_ne (by simp)
  have hm := jet_mul_local h₁ (jet_inverse_linear (y : ℂ)) (by
    filter_upwards [hlocal] with z hz
    exact ⟨(differentiable_id.mul g.1.2) z,
      (((hasDerivAt_id z).const_mul (y : ℂ)).const_sub 1).differentiableAt.inv hz⟩)
  convert hm using 1
  · funext z
    exact div_eq_mul_inv _ _
  · ring
  · ring
  · ring

/-- Including an arbitrary constant prefactor covers both noise coefficients
in (24); the case `y = 0` gives the Gaussian factor. -/
theorem signed_particle_noise_jet (g : E) (y : ℝ) (c : ℂ) :
    OV.Jet (fun z : ℂ => c*z*g.1.1 z/(1-(y : ℂ)*z)) 0 c
      (2*c*((y : ℂ)-(signedGamma g : ℂ))) := by
  have h := jet_const_mul (signed_particle_factor_jet g y) c
  convert h using 1
  · funext z
    ring
  · ring
  · ring
  · ring

/-- For `R = 2Γ²-g''(0)`, its martingale coefficient is `4Γ` times
that of `Γ`, minus that of the second jet. -/
theorem signedSize_particle_noise_coefficient (g : E) (y : ℝ) (c : ℂ) :
    4*(signedGamma g : ℂ)*(-deriv (fun z : ℂ => c*z*g.1.1 z/(1-(y : ℂ)*z)) 0) -
      deriv₂ (fun z : ℂ => c*z*g.1.1 z/(1-(y : ℂ)*z)) 0 =
      -2*c*((signedGamma g : ℂ)+(y : ℂ)) := by
  rw [(signed_particle_noise_jet g y c).first.deriv, deriv₂,
    (signed_particle_noise_jet g y c).second.deriv]
  ring

/-- The first two spectral derivatives of the Hua–Pickrell drift at zero,
as used just before (25)–(26). -/
theorem signedDrift_jet (a b : ℝ) (g : E) :
    OV.Jet (signedDrift a b (g.1.1 : ℂ → ℂ)) 0
      (-2*(b : ℂ) + 2*(a : ℂ)*(signedGamma g : ℂ))
      (4*(b : ℂ)*(signedGamma g : ℂ) - 2 -
        2*(2*(a : ℂ)+1)*((signedGamma g : ℂ)^2-(signedDelta g : ℂ))) := by
  let f : Entire := g.1
  let f₁ := GLNSpde.entireDeriv f
  let f₂ := GLNSpde.entireDeriv f₁
  have hquad : Differentiable ℂ (fun z : ℂ => 2*(b : ℂ)*z + z^2) := by fun_prop
  have hA : Differentiable ℂ (fun z : ℂ => -1 * ((2*(b : ℂ)*z + z^2)*f.1 z)) :=
    (differentiable_const _).mul (hquad.mul f.2)
  have hB : Differentiable ℂ (fun z : ℂ => (2*(a : ℂ))*(z*f₁.1 z)) :=
    (differentiable_const _).mul (differentiable_id.mul f₁.2)
  have hC : Differentiable ℂ (fun z : ℂ => z*z*f₂.1 z) :=
    (differentiable_id.mul differentiable_id).mul f₂.2
  have h₀ := jet_const_mul ((jet_quadratic (b : ℂ)).mul (signed_jet g)
    hquad f.2) (-1)
  have h₁ := jet_const_mul (jet_id.mul (entire_jet f₁)
    differentiable_id f₁.2) (2*(a : ℂ))
  have h₂ := (jet_id.mul jet_id differentiable_id differentiable_id).mul
    (entire_jet f₂) (differentiable_id.mul differentiable_id) f₂.2
  have h := jet_sub (jet_sub h₀ h₁ hA hB) h₂ (hA.sub hB) hC
  convert h using 1
  · funext z
    change -(2*(b : ℂ)*z+z^2)*g.1.1 z - 2*(a : ℂ)*z*deriv (g.1.1 : ℂ → ℂ) z -
      z^2*deriv₂ (g.1.1 : ℂ → ℂ) z =
      -1*((2*(b : ℂ)*z+z^2)*g.1.1 z) - 2*(a : ℂ)*(z*deriv (g.1.1 : ℂ → ℂ) z) -
      z*z*deriv₂ (g.1.1 : ℂ → ℂ) z
    ring
  · ring
  · change _ = -1*(2*(b : ℂ)*1+0* -(signedGamma g : ℂ)) -
      2*(a : ℂ)*(1*deriv (g.1.1 : ℂ → ℂ) 0+0*deriv₂ (g.1.1 : ℂ → ℂ) 0) - _
    simp only [signed_deriv_zero]
    ring
  · simp only [zero_mul, mul_zero, zero_add, add_zero, mul_one]
    change _ = -1*(2+2*(2*(b : ℂ))* -(signedGamma g : ℂ)) -
      2*(a : ℂ)*(2*deriv₂ (g.1.1 : ℂ → ℂ) 0) - 2*deriv₂ (g.1.1 : ℂ → ℂ) 0
    rw [signed_deriv₂_zero]
    ring

/-- Differentiating the bilinear covariance in its second variable at zero
removes the apparent spectral denominator. -/
theorem hasDerivAt_QHP_right_zero (g : E) (z : ℂ) :
    HasDerivAt (fun w => QHP g.1 z w)
      (2*(g.1.1 z * deriv (g.1.1 : ℂ → ℂ) 0 - deriv (g.1.1 : ℂ → ℂ) z)) 0 := by
  by_cases hz : z = 0
  · subst z
    simpa [QHP, Q, covariationDensity] using hasDerivAt_const (0 : ℂ) (0 : ℂ)
  have he : (fun w => QHP g.1 z w) =ᶠ[𝓝 0]
      (fun w => 2*(z*w/(z-w) *
        (g.1.1 z * deriv (g.1.1 : ℂ → ℂ) w - g.1.1 w * deriv (g.1.1 : ℂ → ℂ) z))) := by
    filter_upwards [eventually_ne_nhds (Ne.symm hz)] with w hw
    simp only [QHP, Q, covariationDensity, ite_eq_right (Ne.symm hw)]
  have hden : z - (0 : ℂ) ≠ 0 := by simpa using hz
  have hd := (((hasDerivAt_id (0 : ℂ)).const_mul z).div
      ((hasDerivAt_id (0 : ℂ)).const_sub z) hden).fun_mul
    ((((g.1.2.deriv 0).hasDerivAt).const_mul (g.1.1 z)).fun_sub
      (((g.1.2 0).hasDerivAt).mul_const (deriv (g.1.1 : ℂ → ℂ) z)))
  have hh := (hd.const_mul 2).congr_of_eventuallyEq he
  convert hh using 1
  simp [signed_value_zero]
  field_simp [hz]

/-- The mixed derivative in (25) is `2δ`, including the removable diagonal. -/
theorem QHP_mixed_deriv_zero (g : E) :
    deriv (fun z => deriv (fun w => QHP g.1 z w) 0) 0 = 2*(signedDelta g : ℂ) := by
  have he : (fun z => deriv (fun w => QHP g.1 z w) 0) =
      fun z => 2*(g.1.1 z * deriv (g.1.1 : ℂ → ℂ) 0 - deriv (g.1.1 : ℂ → ℂ) z) :=
    funext fun z => (hasDerivAt_QHP_right_zero g z).deriv
  rw [he]
  have hd := ((((g.1.2 0).hasDerivAt).mul_const (deriv (g.1.1 : ℂ → ℂ) 0)).fun_sub
    ((g.1.2.deriv 0).hasDerivAt)).const_mul 2
  rw [hd.deriv]
  change 2*(deriv (g.1.1 : ℂ → ℂ) 0 * deriv (g.1.1 : ℂ → ℂ) 0 -
    deriv₂ (g.1.1 : ℂ → ℂ) 0) = _
  rw [signed_deriv_zero, signed_deriv₂_zero]
  ring

/-- The sign change `Γ = -g'(0)` gives the drift in (25). -/
theorem signedGamma_drift_coefficient (a b : ℝ) (g : E) :
    -deriv (signedDrift a b (g.1.1 : ℂ → ℂ)) 0 =
      ((2*(b-a*signedGamma g) : ℝ) : ℂ) := by
  rw [(signedDrift_jet a b g).first.deriv]
  push_cast
  ring

/-- The Itô coefficient for `Δ = Γ²-g''(0)`, using the mixed bracket `2δ`. -/
theorem signedDelta_drift_coefficient (a b : ℝ) (g : E) :
    2*(signedGamma g : ℂ)*((2*(b-a*signedGamma g) : ℝ) : ℂ) +
      deriv (fun z => deriv (fun w => QHP g.1 z w) 0) 0 -
      deriv₂ (signedDrift a b (g.1.1 : ℂ → ℂ)) 0 =
      ((2+2*signedGamma g^2-4*a*signedDelta g : ℝ) : ℂ) := by
  rw [QHP_mixed_deriv_zero, deriv₂, (signedDrift_jet a b g).second.deriv]
  push_cast
  ring

/-- The deterministic Itô coefficient for `R = Γ²+Δ`, equation (26).
The differentiation/local-martingale and Itô inputs remain separate. -/
theorem signedSize_drift_coefficient (a b : ℝ) (g : E) :
    4*(signedGamma g : ℂ)*((2*(b-a*signedGamma g) : ℝ) : ℂ) +
      2*deriv (fun z => deriv (fun w => QHP g.1 z w) 0) 0 -
      deriv₂ (signedDrift a b (g.1.1 : ℂ → ℂ)) 0 =
      ((2+4*b*signedGamma g+(2-4*a)*(signedGamma g^2+signedDelta g) : ℝ) : ℂ) := by
  rw [QHP_mixed_deriv_zero, deriv₂, (signedDrift_jet a b g).second.deriv]
  push_cast
  ring

/-- The Gaussian contribution to the squared size-noise coefficient. -/
theorem signedSize_gaussian_variance_coefficient (g : E) :
    (-2*(-Real.sqrt (2*signedGaussian g))*signedGamma g)^2 =
      8*signedGaussian g*signedGamma g^2 := by
  calc
    _ = 4*(Real.sqrt (2*signedGaussian g))^2*signedGamma g^2 := by ring
    _ = _ := by
      rw [Real.sq_sqrt (mul_nonneg (by norm_num) (signedGaussian_nonneg g))]
      ring

/-- Each particle contributes the summand used below (27). -/
theorem signedSize_particle_variance_coefficient (g : E) (i : ℕ) :
    (-2*(-Real.sqrt 2*signedRoot g i)*(signedGamma g+signedRoot g i))^2 =
      8*(signedGamma g*signedRoot g i+signedRoot g i^2)^2 := by
  calc
    _ = 4*(Real.sqrt 2)^2*(signedGamma g*signedRoot g i+signedRoot g i^2)^2 := by ring
    _ = _ := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring

private theorem signed_moment_term_le (g : E) (i : ℕ) :
    (signedGamma g * signedRoot g i + signedRoot g i ^ 2)^2 ≤
      (2*(signedGamma g^2+signedDelta g)) * signedRoot g i^2 := by
  have hi := (summable_signedRoot_sq g).le_tsum i (fun j _ => sq_nonneg (signedRoot g j))
  have hq := signedGaussian_nonneg g
  rw [signedGaussian_eq_sub_tsum] at hq
  have hy : signedRoot g i ^ 2 ≤ signedDelta g := by linarith
  nlinarith [sq_nonneg (signedGamma g * signedRoot g i - signedRoot g i^2),
    mul_nonneg (sq_nonneg (signedRoot g i)) (sub_nonneg.mpr hy)]

/-- The particle series appearing in the variance of the size martingale is summable. -/
theorem summable_signed_moment_terms (g : E) :
    Summable (fun i => (signedGamma g * signedRoot g i + signedRoot g i^2)^2) :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (signed_moment_term_le g)
    ((summable_signedRoot_sq g).mul_left _)

/-- The scalar series bound used in (27). Identifying this series with a stochastic
bracket still requires covariance factorisation and differentiated martingale identities. -/
theorem signedSize_variance_coefficient_le (g : E) :
    8*signedGaussian g*signedGamma g^2 +
      8*∑' i, (signedGamma g*signedRoot g i+signedRoot g i^2)^2 ≤
      16*(signedGamma g^2+signedDelta g)^2 := by
  let mass : ℝ := ∑' i, signedRoot g i^2
  have hm : 0 ≤ mass := tsum_nonneg (fun i => sq_nonneg _)
  have hq := signedGaussian_nonneg g
  have hdelta : signedGaussian g = signedDelta g - mass := signedGaussian_eq_sub_tsum g
  have hd : 0 ≤ signedDelta g := by linarith
  have hs := (summable_signed_moment_terms g).tsum_le_tsum (signed_moment_term_le g)
    ((summable_signedRoot_sq g).mul_left (2*(signedGamma g^2+signedDelta g)))
  rw [tsum_mul_left] at hs
  change (∑' i, (signedGamma g*signedRoot g i+signedRoot g i^2)^2) ≤
    2*(signedGamma g^2+signedDelta g)*mass at hs
  have h1 : 0 ≤ signedGaussian g * signedGamma g^2 := mul_nonneg hq (sq_nonneg _)
  have h2 : 0 ≤ (signedDelta g-mass)*(signedGamma g^2+signedDelta g) :=
    mul_nonneg (by linarith) (add_nonneg (sq_nonneg _) hd)
  nlinarith [sq_nonneg (signedGamma g^2), mul_nonneg (sq_nonneg (signedGamma g)) hd]

/-- The size drift has linear growth, with an explicit constant. This is the
deterministic drift bound used after (27), before the stochastic BDG argument. -/
theorem signedSize_drift_abs_le (a b : ℝ) (g : E) :
    |2+4*b*signedGamma g+(2-4*a)*(signedGamma g^2+signedDelta g)| ≤
      (2+4*|b|+|2-4*a|)*(1+signedGamma g^2+signedDelta g) := by
  let R := signedGamma g^2+signedDelta g
  have hq := signedGaussian_nonneg g
  rw [signedGaussian_eq_sub_tsum] at hq
  have hd : 0 ≤ signedDelta g := by
    have hm : 0 ≤ ∑' i, signedRoot g i^2 := tsum_nonneg (fun i => sq_nonneg _)
    linarith
  have hR : 0 ≤ R := add_nonneg (sq_nonneg _) hd
  have hg : |signedGamma g| ≤ 1+R := by
    dsimp [R]
    nlinarith [sq_nonneg (|signedGamma g|-1), sq_abs (signedGamma g)]
  change |2+4*b*signedGamma g+(2-4*a)*R| ≤ _
  have htri : |2+4*b*signedGamma g+(2-4*a)*R| ≤
      2+4*|b| *|signedGamma g|+|2-4*a| *R := by
    calc
      _ ≤ |2+4*b*signedGamma g|+|(2-4*a)*R| := abs_add_le _ _
      _ ≤ |(2 : ℝ)|+|4*b*signedGamma g|+|(2-4*a)*R| :=
        add_le_add (abs_add_le _ _) le_rfl
      _ = _ := by rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hR]; norm_num
  have hmul := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 4*|b|)
  have ha : 0 ≤ |2-4*a| := abs_nonneg _
  dsimp [R] at htri hR hmul
  nlinarith

end LaguerrePolyaEvolutions
