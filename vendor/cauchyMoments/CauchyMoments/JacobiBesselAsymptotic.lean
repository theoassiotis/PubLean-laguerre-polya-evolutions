module
public import CauchyMoments.JacobiBesselUniformLimit
public import Mathlib.Topology.MetricSpace.Algebra
public import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Actual normalized pseudo-Jacobi evaluations and their first derivatives
converge compact-uniformly to their literal Bessel profiles on the positive half-line. -/

public section
noncomputable section
open Polynomial Set Filter Topology
namespace CauchyMoments

@[expose] def scaledPseudoJacobiRatio (r : ℝ) (N d : ℕ) (hr : 0<r) (x : ℝ) : ℝ :=
  (pseudoJacobiPolynomial (r+((N+d:ℕ):ℝ)) (N+d) (by linarith)).eval (((N+1:ℕ):ℝ)*x)/
    (((N+1:ℕ):ℝ)*x)^(N+d)

@[expose] def jacobiBesselProfile (r x : ℝ) : ℝ :=
  Real.Gamma (r+1/2)*(x⁻¹/2)^(1/2-r)*realBesselJ (r-1/2) x⁻¹

theorem scaledPseudoJacobiRatio_eq_reverse (r : ℝ) (N d : ℕ) (hr : 0<r)
    (x : ℝ) (hx : x≠0) :
    ((scaledPseudoJacobiRatio r N d hr x:ℝ):ℂ)=(scaledJacobiReverse r N d).eval ((x⁻¹:ℝ):ℂ) := by
  rw [scaledJacobiReverse_eq_pseudoJacobi r N d hr _ (Complex.ofReal_ne_zero.mpr (inv_ne_zero hx))]
  have he : ((N+1:ℕ):ℂ)/((x⁻¹:ℝ):ℂ)=((((N+1:ℕ):ℝ)*x:ℝ):ℂ) := by push_cast; rw [div_inv_eq_mul]
  have hm : ((pseudoJacobiPolynomial (r+((N+d:ℕ):ℝ)) (N+d) (by linarith)).map Complex.ofRealHom).eval
      (((((N+1:ℕ):ℝ)*x):ℝ):ℂ)=
      (((pseudoJacobiPolynomial (r+((N+d:ℕ):ℝ)) (N+d) (by linarith)).eval (((N+1:ℕ):ℝ)*x):ℝ):ℂ) :=
    eval_map_apply (f := Complex.ofRealHom) (p := pseudoJacobiPolynomial (r+((N+d:ℕ):ℝ)) (N+d) (by linarith)) _
  rw [he,hm]
  unfold scaledPseudoJacobiRatio
  push_cast
  rw [show (x:ℂ)⁻¹/((N:ℂ)+1)=(((N:ℂ)+1)*(x:ℂ))⁻¹ by rw [mul_inv_rev,div_eq_mul_inv],inv_pow]
  ring

theorem jacobiBesselProfile_eq_limit (r x : ℝ) (hx : 0<x) :
    ((jacobiBesselProfile r x:ℝ):ℂ)=jacobiBesselLimit r ((x⁻¹:ℝ):ℂ) := by
  exact (jacobiBesselLimit_ofReal r x⁻¹ (inv_pos.mpr hx)).symm

private theorem continuousOn_inv_coe : ContinuousOn (fun x : ℝ => ((x⁻¹:ℝ):ℂ)) (Ioi 0) :=
  Complex.continuous_ofReal.comp_continuousOn (continuousOn_id.inv₀ (fun _ hx => hx.ne'))

/-- The actual normalized evaluations of both adjacent polynomial sequences
converge locally uniformly to the actual Bessel expression. -/
theorem tendstoLocallyUniformlyOn_scaledPseudoJacobiRatio (r : ℝ) (d : ℕ) (hr : 0<r) (hd : d≤1) :
    TendstoLocallyUniformlyOn (fun N : ℕ => scaledPseudoJacobiRatio r N d hr)
      (jacobiBesselProfile r) atTop (Ioi 0) := by
  have h := (tendstoLocallyUniformlyOn_scaledJacobiReverse r d hr hd).comp
    (fun x : ℝ => ((x⁻¹:ℝ):ℂ)) (fun _ _ => mem_univ _) continuousOn_inv_coe
  have hR := Complex.uniformContinuous_re.comp_tendstoLocallyUniformlyOn h
  apply hR.congr_right ?_ |>.congr ?_
  · intro x hx
    dsimp only [Function.comp_apply]
    rw [←jacobiBesselProfile_eq_limit r x hx,Complex.ofReal_re]
  · intro N x hx
    change ((scaledJacobiReverse r N d).eval ((x⁻¹:ℝ):ℂ)).re=scaledPseudoJacobiRatio r N d hr x
    rw [←scaledPseudoJacobiRatio_eq_reverse r N d hr x hx.ne',Complex.ofReal_re]

private theorem differentiable_limit (r : ℝ) (hr : 0<r) : Differentiable ℂ (jacobiBesselLimit r) := by
  have h := (tendstoLocallyUniformlyOn_scaledJacobiReverse r 0 hr (by norm_num)).differentiableOn
    (Eventually.of_forall (fun N => (scaledJacobiReverse r N 0).differentiable.differentiableOn)) isOpen_univ
  exact differentiableOn_univ.mp h

theorem deriv_scaledPseudoJacobiRatio (r : ℝ) (N d : ℕ) (hr : 0<r) (x : ℝ) (hx : 0<x) :
    deriv (scaledPseudoJacobiRatio r N d hr) x=
      (-x^2)⁻¹*(deriv (fun z : ℂ => (scaledJacobiReverse r N d).eval z) ((x⁻¹:ℝ):ℂ)).re := by
  have h := ((scaledJacobiReverse r N d).differentiable ((x⁻¹:ℝ):ℂ)).hasDerivAt.real_of_complex
  have hc := h.comp x (hasDerivAt_inv hx.ne')
  have he : (fun y : ℝ => ((scaledJacobiReverse r N d).eval ((y⁻¹:ℝ):ℂ)).re)=ᶠ[𝓝 x]
      scaledPseudoJacobiRatio r N d hr := by
    filter_upwards [eventually_ne_nhds hx.ne'] with y hy
    rw [←scaledPseudoJacobiRatio_eq_reverse r N d hr y hy,Complex.ofReal_re]
  rw [(hc.congr_of_eventuallyEq he.symm).deriv]
  rw [inv_neg]
  ring

theorem deriv_jacobiBesselProfile (r : ℝ) (hr : 0<r) (x : ℝ) (hx : 0<x) :
    deriv (jacobiBesselProfile r) x=(-x^2)⁻¹*(deriv (jacobiBesselLimit r) ((x⁻¹:ℝ):ℂ)).re := by
  have h := ((differentiable_limit r hr) ((x⁻¹:ℝ):ℂ)).hasDerivAt.real_of_complex
  have hc := h.comp x (hasDerivAt_inv hx.ne')
  have he : (fun y : ℝ => (jacobiBesselLimit r ((y⁻¹:ℝ):ℂ)).re)=ᶠ[𝓝 x] jacobiBesselProfile r := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    rw [←jacobiBesselProfile_eq_limit r y hy,Complex.ofReal_re]
  rw [(hc.congr_of_eventuallyEq he.symm).deriv]
  rw [inv_neg]
  ring

/-- First actual analytic derivatives of the normalized source polynomials
converge locally uniformly, including the reciprocal-variable chain factor. -/
theorem tendstoLocallyUniformlyOn_deriv_scaledPseudoJacobiRatio (r : ℝ) (d : ℕ)
    (hr : 0<r) (hd : d≤1) :
    TendstoLocallyUniformlyOn (fun N : ℕ => deriv (scaledPseudoJacobiRatio r N d hr))
      (deriv (jacobiBesselProfile r)) atTop (Ioi 0) := by
  have h := (tendstoLocallyUniformlyOn_deriv_scaledJacobiReverse r d hr hd).comp
    (fun x : ℝ => ((x⁻¹:ℝ):ℂ)) (fun _ _ => mem_univ _) continuousOn_inv_coe
  have hR := Complex.uniformContinuous_re.comp_tendstoLocallyUniformlyOn h
  have hfactor : ContinuousOn (fun x : ℝ => (-x^2)⁻¹) (Ioi 0) :=
    (continuous_id.pow 2).neg.continuousOn.inv₀ (fun _ hx => neg_ne_zero.mpr (pow_ne_zero 2 hx.ne'))
  have hlim : ContinuousOn (fun x : ℝ => (deriv (jacobiBesselLimit r) ((x⁻¹:ℝ):ℂ)).re) (Ioi 0) :=
    Complex.continuous_re.comp_continuousOn
      ((((differentiable_limit r hr).contDiff (n := 1)).continuous_deriv (by norm_num)).comp_continuousOn continuousOn_inv_coe)
  have hconst : TendstoUniformlyOn (fun _ : ℕ => fun x : ℝ => (-x^2)⁻¹)
      (fun x : ℝ => (-x^2)⁻¹) atTop (Ioi 0) := by
    intro u hu
    exact Eventually.of_forall (fun _ _ _ => refl_mem_uniformity hu)
  have hmul := hconst.tendstoLocallyUniformlyOn.mul₀ hR hfactor hlim
  apply hmul.congr_right ?_ |>.congr ?_
  · intro x hx
    exact (deriv_jacobiBesselProfile r hr x hx).symm
  · intro N x hx
    exact (deriv_scaledPseudoJacobiRatio r N d hr x hx).symm

/-- Compact-uniform actual normalized polynomial asymptotics on every
compact subset of the positive half-line. -/
theorem tendstoUniformlyOn_scaledPseudoJacobiRatio (r : ℝ) (d : ℕ) (hr : 0<r) (hd : d≤1)
    (K : Set ℝ) (hK : IsCompact K) (hKpos : K⊆Ioi 0) :
    TendstoUniformlyOn (fun N : ℕ => scaledPseudoJacobiRatio r N d hr)
      (jacobiBesselProfile r) atTop K :=
  ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_Ioi).mp
    (tendstoLocallyUniformlyOn_scaledPseudoJacobiRatio r d hr hd)) K hKpos hK

theorem tendstoUniformlyOn_deriv_scaledPseudoJacobiRatio (r : ℝ) (d : ℕ) (hr : 0<r) (hd : d≤1)
    (K : Set ℝ) (hK : IsCompact K) (hKpos : K⊆Ioi 0) :
    TendstoUniformlyOn (fun N : ℕ => deriv (scaledPseudoJacobiRatio r N d hr))
      (deriv (jacobiBesselProfile r)) atTop K :=
  ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_Ioi).mp
    (tendstoLocallyUniformlyOn_deriv_scaledPseudoJacobiRatio r d hr hd)) K hKpos hK

end CauchyMoments
end
