module
public import CauchyMoments.BesselSonineMellinKernel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The actual square-Weber Gamma evaluation from Sonine, proved absolute
Fubini and the actual single-J Mellin integral. -/

public section
noncomputable section
open MeasureTheory Set
namespace CauchyMoments

theorem integral_besselSonineMellin_fiber (a l t : ℝ) (ha : 0<a)
    (hl : 1/2<l) (hla : l<2*a+1) :
    (∫ x : ℝ in Ioi 0,besselSonineMellinKernel a l (t,x))=
      ((1/2:ℝ)*Real.Gamma ((2*a-l+1)/2)/Real.Gamma ((2*a+l+1)/2))*
        (1+t^2)^(-((l+1)/2)) := by
  have hw : 0<1+t^2 := by positivity
  have he : (fun x : ℝ => besselSonineMellinKernel a l (t,x))=
      fun x : ℝ => (1+t^2)^(-1:ℝ)*(x^(-l)*realBesselJ (2*a) ((2*(1+t^2)^(-(1/2:ℝ)))*x)) := by
    funext x
    unfold besselSonineMellinKernel
    rw [show 2*x*(1+t^2)^(-(1/2:ℝ))=2*(1+t^2)^(-(1/2:ℝ))*x by ring]
    ring
  rw [he,integral_const_mul,integral_mellin_dilation _ _ _ (by positivity),
    integral_besselMellin (2*a) l (by linarith) hl hla,←mul_assoc,sonineMellin_scale_power l _ hw,show -(l+1)/2= -((l+1)/2) by ring]
  have h2 : (2:ℝ)^(l-1)*(2:ℝ)^(-l)=1/2 := by
    rw [←Real.rpow_add (by norm_num : (0:ℝ)<2),show l-1+-l=(-1:ℝ) by ring]
    norm_num
  calc
    _ = ((2:ℝ)^(l-1)*(2:ℝ)^(-l))*
        (Real.Gamma ((2*a-l+1)/2)/Real.Gamma ((2*a+l+1)/2))*(1+t^2)^(-((l+1)/2)) := by ring
    _ = _ := by rw [h2]; ring

theorem integral_besselSonineMellin_other_fiber (a l x : ℝ) (ha : 0<a) (hx : 0<x) :
    (2/Real.pi)*(∫ t : ℝ in Ioi 0,besselSonineMellinKernel a l (t,x))=
      x^(-l)*realBesselJ a x*realBesselJ a x := by
  have he : (fun t : ℝ => besselSonineMellinKernel a l (t,x))=
      fun t : ℝ => x^(-l)*((1+t^2)^(-1:ℝ)*realBesselJ (2*a) (2*x*(1+t^2)^(-(1/2:ℝ)))) := by
    funext t
    unfold besselSonineMellinKernel
    ring
  rw [he,integral_const_mul]
  have h := realBesselJ_sq_eq_sonine_integral a x ha hx
  rw [mul_left_comm,←h]
  ring

/-- Actual square-Bessel Mellin integral on the absolute single-J/Fubini
strip. No product identity, convergence estimate or integral evaluation
is supplied as an outer hypothesis. -/
theorem integral_besselSquare_weber (a l : ℝ) (ha : 0<a)
    (hl : 1/2<l) (hla : l<2*a+1) :
    (∫ x : ℝ in Ioi 0,x^(-l)*realBesselJ a x*realBesselJ a x)=
      Real.Gamma (l/2)*Real.Gamma (a+(1-l)/2)/
        (2*Real.sqrt Real.pi*Real.Gamma ((l+1)/2)*Real.Gamma (a+(1+l)/2)) := by
  have hi := integrable_besselSonineMellinKernel a l ha hl hla
  calc
    _ = (2/Real.pi)*(∫ x : ℝ in Ioi 0,∫ t : ℝ in Ioi 0,besselSonineMellinKernel a l (t,x)) := by
      rw [←integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi (fun x hx => (integral_besselSonineMellin_other_fiber a l x ha hx).symm)
    _ = (2/Real.pi)*(∫ t : ℝ in Ioi 0,∫ x : ℝ in Ioi 0,besselSonineMellinKernel a l (t,x)) :=
      congrArg (fun z : ℝ => (2/Real.pi)*z) (integral_integral_swap (f := fun t x : ℝ => besselSonineMellinKernel a l (t,x)) hi).symm
    _ = (2/Real.pi)*(∫ t : ℝ in Ioi 0,
        ((1/2:ℝ)*Real.Gamma ((2*a-l+1)/2)/Real.Gamma ((2*a+l+1)/2))*(1+t^2)^(-((l+1)/2))) := by
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioi (fun t _ => integral_besselSonineMellin_fiber a l t ha hl hla)
    _ = _ := by
      rw [integral_const_mul,integral_quadraticPower ((l+1)/2) (by linarith),
        show (2*a-l+1)/2=a+(1-l)/2 by ring,show (2*a+l+1)/2=a+(1+l)/2 by ring,
        show (l+1)/2-1/2=l/2 by ring]
      have hp : Real.sqrt Real.pi≠0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      nth_rw 1 [←Real.sq_sqrt Real.pi_pos.le]
      field_simp

end CauchyMoments
end
