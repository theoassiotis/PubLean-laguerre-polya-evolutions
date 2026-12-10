module
public import CauchyMoments.JacobiBesselAsymptotic
public import CauchyMoments.BesselLimitDensity
public import CauchyMoments.CauchyDensityScaleConstant
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Actual Bessel-profile continuity and identification of the limiting density Wronskian. -/

public section
noncomputable section
open Set Filter Topology
namespace CauchyMoments

@[expose] def cauchyBesselProfileWronskian (s x : ℝ) : ℝ :=
  jacobiBesselProfile s x*jacobiBesselProfile (s+1) x+
    x*(jacobiBesselProfile (s+1) x*deriv (jacobiBesselProfile s) x-
      jacobiBesselProfile s x*deriv (jacobiBesselProfile (s+1)) x)

theorem differentiable_jacobiBesselLimit (r : ℝ) (hr : 0<r) : Differentiable ℂ (jacobiBesselLimit r) := by
  apply differentiableOn_univ.mp
  exact (tendstoLocallyUniformlyOn_scaledJacobiReverse r 0 hr (by norm_num)).differentiableOn
    (Eventually.of_forall (fun N => (scaledJacobiReverse r N 0).differentiable.differentiableOn)) isOpen_univ

private theorem continuousOn_inv_coe61 : ContinuousOn (fun x : ℝ => ((x⁻¹:ℝ):ℂ)) (Ioi 0) :=
  Complex.continuous_ofReal.comp_continuousOn (continuousOn_id.inv₀ (fun _ hx => hx.ne'))

theorem continuousOn_jacobiBesselProfile (r : ℝ) (hr : 0<r) : ContinuousOn (jacobiBesselProfile r) (Ioi 0) := by
  have hc := Complex.continuous_re.comp_continuousOn
    ((differentiable_jacobiBesselLimit r hr).continuous.comp_continuousOn
      continuousOn_inv_coe61)
  apply hc.congr
  intro x hx
  change jacobiBesselProfile r x=(jacobiBesselLimit r ((x⁻¹:ℝ):ℂ)).re
  rw [←jacobiBesselProfile_eq_limit r x hx,Complex.ofReal_re]

theorem continuousOn_deriv_jacobiBesselProfile (r : ℝ) (hr : 0<r) :
    ContinuousOn (deriv (jacobiBesselProfile r)) (Ioi 0) := by
  have hfactor : ContinuousOn (fun x : ℝ => (-x^2)⁻¹) (Ioi 0) :=
    (continuous_id.pow 2).neg.continuousOn.inv₀ (fun _ hx => neg_ne_zero.mpr (pow_ne_zero 2 hx.ne'))
  have hc := Complex.continuous_re.comp_continuousOn
    ((((differentiable_jacobiBesselLimit r hr).contDiff (n := 1)).continuous_deriv (by norm_num)).comp_continuousOn
      continuousOn_inv_coe61)
  apply (hfactor.mul hc).congr
  intro x hx
  exact deriv_jacobiBesselProfile r hr x hx

private theorem profile_power (s r x : ℝ) (hx : 0<x) :
    (2:ℝ)^s*x^(-r)*(x⁻¹/2)^(1/2-r)=(2:ℝ)^(s+r-1/2)*x^(-(1/2:ℝ)) := by
  rw [Real.div_rpow (inv_nonneg.mpr hx.le) (by norm_num : (0:ℝ)≤2),Real.inv_rpow hx.le,←Real.rpow_neg hx.le,
    div_eq_mul_inv,←Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
  calc
    _ = ((2:ℝ)^s*(2:ℝ)^(-(1/2-r)))*(x^(-r)*x^(-(1/2-r))) := by ring
    _ = _ := by rw [←Real.rpow_add (by norm_num : (0:ℝ)<2),←Real.rpow_add hx]; congr 1 <;> congr 1 <;> ring

theorem besselLimitP_eq_profile (s x : ℝ) (hx : 0<x) :
    besselLimitP s x=(2:ℝ)^s*x^(-s)*jacobiBesselProfile s x := by
  unfold besselLimitP jacobiBesselProfile
  rw [show (2:ℝ)^s*x^(-s)*(Real.Gamma (s+1/2)*(x⁻¹/2)^(1/2-s)*realBesselJ (s-1/2) x⁻¹)=
    ((2:ℝ)^s*x^(-s)*(x⁻¹/2)^(1/2-s))*Real.Gamma (s+1/2)*realBesselJ (s-1/2) x⁻¹ by ring,profile_power s s x hx]
  rw [show s+s-1/2=2*s-1/2 by ring]
  ring

theorem besselLimitQ_eq_profile (s x : ℝ) (hx : 0<x) :
    besselLimitQ s x=(2:ℝ)^s*x^(-s-1)*jacobiBesselProfile (s+1) x := by
  unfold besselLimitQ jacobiBesselProfile
  rw [show -s-1= -(s+1) by ring,
    show (2:ℝ)^s*x^(-(s+1))*(Real.Gamma (s+1+1/2)*(x⁻¹/2)^(1/2-(s+1))*realBesselJ (s+1-1/2) x⁻¹)=
      ((2:ℝ)^s*x^(-(s+1))*(x⁻¹/2)^(1/2-(s+1)))*Real.Gamma (s+1+1/2)*realBesselJ (s+1-1/2) x⁻¹ by ring,
    profile_power s (s+1) x hx,show s+(s+1)-1/2=2*s+1/2 by ring,
    show s+1+1/2=s+3/2 by ring,show s+1-1/2=s+1/2 by ring]
  ring

private theorem differentiable_profile (r x : ℝ) (hr : 0<r) (hx : 0<x) :
    DifferentiableAt ℝ (jacobiBesselProfile r) x := by
  have h := ((differentiable_jacobiBesselLimit r hr) ((x⁻¹:ℝ):ℂ)).hasDerivAt.real_of_complex
  have hc := h.comp x (hasDerivAt_inv hx.ne')
  have he : jacobiBesselProfile r=ᶠ[𝓝 x] (fun y : ℝ => (jacobiBesselLimit r ((y⁻¹:ℝ):ℂ)).re) := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    rw [←jacobiBesselProfile_eq_limit r y hy,Complex.ofReal_re]
  exact (hc.congr_of_eventuallyEq he).differentiableAt

private theorem weighted_profile_wronskian (f g : ℝ → ℝ) (s x : ℝ) (hx : 0<x)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    let P := fun t : ℝ => (2:ℝ)^s*t^(-s)*f t
    let Q := fun t : ℝ => (2:ℝ)^s*t^(-s-1)*g t
    Q x*deriv P x-deriv Q x*P x=
      (2:ℝ)^(2*s)*x^(-2*s-2)*(f x*g x+x*(g x*deriv f x-f x*deriv g x)) := by
  have hp := (((Real.hasDerivAt_rpow_const (p := -s) (Or.inl hx.ne')).const_mul ((2:ℝ)^s)).mul hf.hasDerivAt).deriv
  have hq := (((Real.hasDerivAt_rpow_const (p := -s-1) (Or.inl hx.ne')).const_mul ((2:ℝ)^s)).mul hg.hasDerivAt).deriv
  change deriv (fun t : ℝ => (2:ℝ)^s*t^(-s)*f t) x=_ at hp
  change deriv (fun t : ℝ => (2:ℝ)^s*t^(-s-1)*g t) x=_ at hq
  dsimp only
  rw [hp,hq]
  have h1 : x^(-s-1)=x^(-s)/x := by rw [Real.rpow_sub hx,Real.rpow_one]
  have h2 : x^(-s-1-1)=x^(-s)/x^2 := by
    rw [show -s-1-1= -s-2 by ring,Real.rpow_sub hx,Real.rpow_two]
  have hxS : x^(-2*s-2)=(x^(-s))^2/x^2 := by
    rw [Real.rpow_sub hx,Real.rpow_two,←Real.rpow_natCast (x^(-s)) 2,←Real.rpow_mul hx.le]
    congr 2
    ring
  have hpow : (2:ℝ)^(2*s)=((2:ℝ)^s)^2 := by
    rw [←Real.rpow_natCast ((2:ℝ)^s) 2,←Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
    congr 1
    ring
  rw [h1,h2,hxS,hpow]
  field_simp
  ring

theorem limitingCauchyBesselDensity_eq_profileWronskian (s x : ℝ) (hs : 1/2<s) (hx : 0<x) :
    limitingCauchyBesselDensity s x=
      cauchyDensityScaleLimit s*x^(-2*s-2)*cauchyBesselProfileWronskian s x := by
  have hP : besselLimitP s=ᶠ[𝓝 x] (fun t : ℝ => (2:ℝ)^s*t^(-s)*jacobiBesselProfile s t) := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    exact besselLimitP_eq_profile s t ht
  have hQ : besselLimitQ s=ᶠ[𝓝 x] (fun t : ℝ => (2:ℝ)^s*t^(-s-1)*jacobiBesselProfile (s+1) t) := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    exact besselLimitQ_eq_profile s t ht
  have hw := weighted_profile_wronskian (jacobiBesselProfile s) (jacobiBesselProfile (s+1)) s x hx
    (differentiable_profile s x (by linarith) hx) (differentiable_profile (s+1) x (by linarith) hx)
  unfold limitingCauchyBesselDensity
  rw [hP.deriv_eq,hQ.deriv_eq,besselLimitP_eq_profile s x hx,besselLimitQ_eq_profile s x hx,hw]
  change (Real.Gamma (s+1)^2/(Real.pi*Real.Gamma (2*s+1)*Real.Gamma (2*s+2)))*
    ((2:ℝ)^(2*s)*x^(-2*s-2)*cauchyBesselProfileWronskian s x)=_
  have hc : Real.Gamma (s+1)^2/(Real.pi*Real.Gamma (2*s+1)*Real.Gamma (2*s+2))*(2:ℝ)^(2*s)=
      cauchyDensityScaleLimit s := by
    have hg := Real.Gamma_mul_Gamma_add_half (s+1/2)
    rw [show s+1/2+1/2=s+1 by ring,show 2*(s+1/2)=2*s+1 by ring,
      show 1-(2*s+1)= -(2*s) by ring,Real.rpow_neg (by norm_num : (0:ℝ)≤2)] at hg
    have he : Real.Gamma (2*s+1)=Real.Gamma (s+1/2)*Real.Gamma (s+1)*(2:ℝ)^(2*s)/Real.sqrt Real.pi := by
      have hp : Real.sqrt Real.pi≠0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      apply (eq_div_iff hp).mpr
      rw [hg]
      field_simp
    rw [he]
    unfold cauchyDensityScaleLimit
    have hG : Real.Gamma (s+1)≠0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hp : Real.sqrt Real.pi≠0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h2 : (2:ℝ)^(2*s)≠0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    nth_rw 1 [←Real.sq_sqrt Real.pi_pos.le]
    field_simp
  rw [←mul_assoc,←mul_assoc,hc]


end CauchyMoments
end
