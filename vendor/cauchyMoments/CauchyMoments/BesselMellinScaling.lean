module
public import CauchyMoments.BesselMellinIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Actual positive dilation of single-Bessel Mellin integrals, including norm fibers. -/

public section
noncomputable section
open MeasureTheory Set
namespace CauchyMoments

theorem mellin_dilation_power (c x l : ℝ) (hc : 0<c) (hx : 0<x) :
    x^(-l)=c^l*(c*x)^(-l) := by
  rw [Real.mul_rpow hc.le hx.le,←mul_assoc,←Real.rpow_add hc,
    add_neg_cancel,Real.rpow_zero,one_mul]

/-- Positive dilation in an actual Mellin integral. This is a change of
variables identity for the total integral; it makes no convergence claim. -/
theorem integral_mellin_dilation (f : ℝ → ℝ) (l c : ℝ) (hc : 0<c) :
    (∫ x : ℝ in Ioi 0,x^(-l)*f (c*x))=
      c^(l-1)*(∫ x : ℝ in Ioi 0,x^(-l)*f x) := by
  have hs := integral_comp_mul_left_Ioi (fun x : ℝ => x^(-l)*f x) 0 hc
  rw [mul_zero,smul_eq_mul] at hs
  calc
    _ = ∫ x : ℝ in Ioi 0,c^l*((c*x)^(-l)*f (c*x)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      dsimp only
      rw [mellin_dilation_power c x l hc hx]
      ring
    _ = c^l*(c⁻¹*(∫ x : ℝ in Ioi 0,x^(-l)*f x)) := by rw [integral_const_mul,hs]
    _ = _ := by rw [Real.rpow_sub hc,Real.rpow_one]; ring

theorem integrableOn_scaled_besselMellin (a l c : ℝ) (ha : 0<a)
    (hl : 1/2<l) (hla : l<a+1) (hc : 0<c) :
    IntegrableOn (fun x : ℝ => x^(-l)*realBesselJ a (c*x)) (Ioi 0) := by
  have hi := integrableOn_besselMellin a l ha hl hla
  have hs := (integrableOn_Ioi_comp_mul_left_iff (fun x : ℝ => x^(-l)*realBesselJ a x) 0 hc).mpr
    (by simpa only [mul_zero] using hi)
  apply IntegrableOn.congr_fun (hs.const_mul (c^l)) _ measurableSet_Ioi
  intro x hx
  dsimp only
  rw [mellin_dilation_power c x l hc hx]
  ring

theorem integral_norm_scaled_besselMellin (a l c : ℝ) (hc : 0<c) :
    (∫ x : ℝ in Ioi 0,‖x^(-l)*realBesselJ a (c*x)‖)=
      c^(l-1)*(∫ x : ℝ in Ioi 0,‖x^(-l)*realBesselJ a x‖) := by
  calc
    _ = ∫ x : ℝ in Ioi 0,x^(-l)*|realBesselJ a (c*x)| := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      dsimp only
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hx _)]
    _ = c^(l-1)*(∫ x : ℝ in Ioi 0,x^(-l)*|realBesselJ a x|) :=
      integral_mellin_dilation (fun x => |realBesselJ a x|) l c hc
    _ = _ := by
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      dsimp only
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hx _)]

end CauchyMoments
end
