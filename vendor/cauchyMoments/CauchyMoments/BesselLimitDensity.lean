module
public import CauchyMoments.RealBessel
public import CauchyMoments.BesselMomentConstants
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The corrected literal Section6 Bessel density, its actual Wronskian and reciprocal Mellin transport.
No Bessel-product integrability or Gamma integral evaluation is asserted in this module. -/

public section
noncomputable section
open MeasureTheory Set
namespace CauchyMoments

@[expose] def besselLimitP (s x : ℝ) : ℝ :=
  (2:ℝ)^(2*s-1/2)*Real.Gamma (s+1/2)*x^(-(1/2:ℝ))*realBesselJ (s-1/2) x⁻¹

@[expose] def besselLimitQ (s x : ℝ) : ℝ :=
  (2:ℝ)^(2*s+1/2)*Real.Gamma (s+3/2)*x^(-(1/2:ℝ))*realBesselJ (s+1/2) x⁻¹



@[expose] def limitingCauchyBesselDensity (s x : ℝ) : ℝ :=
  Real.Gamma (s+1)^2/(Real.pi*Real.Gamma (2*s+1)*Real.Gamma (2*s+2))*
    (besselLimitQ s x*deriv (besselLimitP s) x-deriv (besselLimitQ s) x*besselLimitP s x)

@[expose] def besselDensityWronskian (s t : ℝ) : ℝ :=
  deriv (realBesselJ (s+1/2)) t*realBesselJ (s-1/2) t-
    realBesselJ (s+1/2) t*deriv (realBesselJ (s-1/2)) t

private theorem weighted_inv_wronskian (f g : ℝ → ℝ) (a b x : ℝ) (hx : 0<x)
    (hf : DifferentiableAt ℝ f x⁻¹) (hg : DifferentiableAt ℝ g x⁻¹) :
    let P := fun t : ℝ => a*t^(-(1/2:ℝ))*f t⁻¹
    let Q := fun t : ℝ => b*t^(-(1/2:ℝ))*g t⁻¹
    Q x*deriv P x-deriv Q x*P x=
      a*b/x^3*(deriv g x⁻¹*f x⁻¹-g x⁻¹*deriv f x⁻¹) := by
  have hw := (hasDerivAt_id x).rpow_const (p := -(1/2:ℝ)) (Or.inl hx.ne')
  have hi := hasDerivAt_inv hx.ne'
  have hp := ((hw.const_mul a).mul (hf.hasDerivAt.comp x hi)).deriv
  have hq := ((hw.const_mul b).mul (hg.hasDerivAt.comp x hi)).deriv
  have hsquare : (x^(-(1/2:ℝ)))^2=x⁻¹ := by
    rw [←Real.rpow_two,←Real.rpow_mul hx.le]
    rw [show (-(1/2:ℝ))*2=(-1:ℝ) by ring,Real.rpow_neg_one]
  change deriv (fun t : ℝ => a*t^(-(1/2:ℝ))*f t⁻¹) x=_ at hp
  change deriv (fun t : ℝ => b*t^(-(1/2:ℝ))*g t⁻¹) x=_ at hq
  dsimp only
  rw [hp,hq]
  calc
    _ = a*b*(x^(-(1/2:ℝ)))^2/x^2*(deriv g x⁻¹*f x⁻¹-g x⁻¹*deriv f x⁻¹) := by
      dsimp
      ring
    _ = _ := by rw [hsquare]; field_simp

theorem limitingCauchyBesselDensity_eq_wronskian (s x : ℝ) (hs : 1/2<s) (hx : 0<x) :
    limitingCauchyBesselDensity s x=besselDensityWronskian s x⁻¹/(2*x^3) := by
  have hf := (hasDerivAt_realBesselJ (s-1/2) x⁻¹ (inv_pos.mpr hx)).differentiableAt
  have hg := (hasDerivAt_realBesselJ (s+1/2) x⁻¹ (inv_pos.mpr hx)).differentiableAt
  have hw := weighted_inv_wronskian (realBesselJ (s-1/2)) (realBesselJ (s+1/2))
    ((2:ℝ)^(2*s-1/2)*Real.Gamma (s+1/2))
    ((2:ℝ)^(2*s+1/2)*Real.Gamma (s+3/2)) x hx hf hg
  change besselLimitQ s x*deriv (besselLimitP s) x-deriv (besselLimitQ s) x*besselLimitP s x=_ at hw
  unfold limitingCauchyBesselDensity
  rw [hw]
  have hc : Real.Gamma (s+1)^2/(Real.pi*Real.Gamma (2*s+1)*Real.Gamma (2*s+2))*
      (((2:ℝ)^(2*s-1/2)*Real.Gamma (s+1/2))*((2:ℝ)^(2*s+1/2)*Real.Gamma (s+3/2)))=1/2 := by
    have hp : (2:ℝ)^(2*s-1/2)*(2:ℝ)^(2*s+1/2)=(2:ℝ)^(4*s) := by
      rw [←Real.rpow_add (by norm_num : (0:ℝ)<2)]
      congr 1
      ring
    calc
      _ = correctedBesselDensityCoefficient s := by
        unfold correctedBesselDensityCoefficient
        rw [show Real.Gamma (s+1)^2/(Real.pi*Real.Gamma (2*s+1)*Real.Gamma (2*s+2))*
            (((2:ℝ)^(2*s-1/2)*Real.Gamma (s+1/2))*((2:ℝ)^(2*s+1/2)*Real.Gamma (s+3/2)))=
          Real.Gamma (s+1)^2*Real.Gamma (s+1/2)*Real.Gamma (s+3/2)*
            ((2:ℝ)^(2*s-1/2)*(2:ℝ)^(2*s+1/2))/
              (Real.pi*Real.Gamma (2*s+1)*Real.Gamma (2*s+2)) by ring,hp]
      _ = _ := correctedBesselDensityCoefficient_eq_half s hs
  unfold besselDensityWronskian
  rw [show Real.Gamma (s+1)^2/(Real.pi*Real.Gamma (2*s+1)*Real.Gamma (2*s+2))*
      (((2:ℝ)^(2*s-1/2)*Real.Gamma (s+1/2))*((2:ℝ)^(2*s+1/2)*Real.Gamma (s+3/2))/x^3*
        (deriv (realBesselJ (s+1/2)) x⁻¹*realBesselJ (s-1/2) x⁻¹-
          realBesselJ (s+1/2) x⁻¹*deriv (realBesselJ (s-1/2)) x⁻¹))=
    (Real.Gamma (s+1)^2/(Real.pi*Real.Gamma (2*s+1)*Real.Gamma (2*s+2))*
      (((2:ℝ)^(2*s-1/2)*Real.Gamma (s+1/2))*((2:ℝ)^(2*s+1/2)*Real.Gamma (s+3/2))))/x^3*
        (deriv (realBesselJ (s+1/2)) x⁻¹*realBesselJ (s-1/2) x⁻¹-
          realBesselJ (s+1/2) x⁻¹*deriv (realBesselJ (s-1/2)) x⁻¹) by ring,hc]
  ring

theorem limitingBesselMoment_inversion_integrand (s y t : ℝ) (hs : 1/2<s) (ht : 0<t) :
    t^(-2:ℝ)*((t⁻¹)^y*limitingCauchyBesselDensity s t⁻¹)=
      (1/2:ℝ)*(t^(1-y)*besselDensityWronskian s t) := by
  rw [limitingCauchyBesselDensity_eq_wronskian s t⁻¹ hs (inv_pos.mpr ht),inv_inv,
    show t^(-2:ℝ)=(t^2)⁻¹ by rw [Real.rpow_neg ht.le,Real.rpow_two],Real.inv_rpow ht.le,Real.rpow_sub ht (1:ℝ) y,Real.rpow_one]
  field_simp

/-- Actual reciprocal change of variables for the corrected source density.
This is an identity of total Bochner integrals, not a convergence claim. -/
theorem integral_limitingBesselMoment_inversion (s y : ℝ) (hs : 1/2<s) :
    (∫ x : ℝ in Ioi 0,x^y*limitingCauchyBesselDensity s x)=
      (1/2:ℝ)*∫ t : ℝ in Ioi 0,t^(1-y)*besselDensityWronskian s t := by
  have he := integral_comp_rpow_Ioi (fun x : ℝ => x^y*limitingCauchyBesselDensity s x)
    (p := -1) (by norm_num)
  norm_num only [abs_neg,abs_one,one_mul,show (-1:ℝ)-1=-2 by norm_num,Real.rpow_neg_one,smul_eq_mul] at he
  rw [←he,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  exact limitingBesselMoment_inversion_integrand s y t hs ht

theorem integrableOn_limitingBesselMoment_inversion_iff (s y : ℝ) (hs : 1/2<s) :
    IntegrableOn (fun x : ℝ => x^y*limitingCauchyBesselDensity s x) (Ioi 0) ↔
      IntegrableOn (fun t : ℝ => t^(1-y)*besselDensityWronskian s t) (Ioi 0) := by
  have he := integrableOn_Ioi_comp_rpow_iff (fun x : ℝ => x^y*limitingCauchyBesselDensity s x)
    (p := -1) (by norm_num)
  norm_num only [abs_neg,abs_one,one_mul,show (-1:ℝ)-1=-2 by norm_num,Real.rpow_neg_one,smul_eq_mul] at he
  have hi : IntegrableOn (fun t : ℝ => t^(-2:ℝ)*((t⁻¹)^y*limitingCauchyBesselDensity s t⁻¹)) (Ioi 0) ↔
      IntegrableOn (fun t : ℝ => (1/2:ℝ)*(t^(1-y)*besselDensityWronskian s t)) (Ioi 0) :=
    integrableOn_congr_fun (fun t ht => limitingBesselMoment_inversion_integrand s y t hs ht) measurableSet_Ioi
  exact he.symm.trans (hi.trans (integrable_const_mul_iff (by norm_num : IsUnit (1/2:ℝ)) _))

end CauchyMoments
end
