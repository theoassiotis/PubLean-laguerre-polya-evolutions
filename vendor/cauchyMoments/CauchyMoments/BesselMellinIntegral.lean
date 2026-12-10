module
public import CauchyMoments.BesselMellinKernel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! The actual absolutely convergent single-Bessel Mellin integral and its Gamma quotient. -/

public section
noncomputable section
open MeasureTheory Set
namespace CauchyMoments

theorem integral_besselMellinGaussian_kernel_left (a l b : ℝ) (ha : 0<a) (hb : 0<b) :
    (∫ x : ℝ in Ioi 0,besselMellinGaussianKernel a l (x,b))=
      b^((a+l+1)/2-1)*(2*b)^(-(a+1))*Real.exp (-1/(4*b)) := by
  have he : (fun x : ℝ => besselMellinGaussianKernel a l (x,b))=
      fun x : ℝ => b^((a+l+1)/2-1)*(x^(a+1)*Real.exp (-b*x^2)*realBesselJ a x) := by
    funext x
    unfold besselMellinGaussianKernel
    ring
  rw [he,integral_const_mul,integral_gaussianBessel a b ha hb]
  ring

theorem besselMellinGaussian_outer_integrand (a l b : ℝ) (hb : 0<b) :
    b^((a+l+1)/2-1)*(2*b)^(-(a+1))*Real.exp (-1/(4*b))=
      (2:ℝ)^(-(a+1))*(b^(-((a-l+1)/2)-1)*Real.exp (-(1/4:ℝ)/b)) := by
  have hp : b^((a+l+1)/2-1)*(2*b)^(-(a+1))=
      (2:ℝ)^(-(a+1))*b^(-((a-l+1)/2)-1) := by
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hb.le]
    calc
      _ = (2:ℝ)^(-(a+1))*(b^((a+l+1)/2-1)*b^(-(a+1))) := by ring
      _ = _ := by
        rw [←Real.rpow_add hb]
        congr 2
        ring
  rw [hp,show -1/(4*b)=-(1/4:ℝ)/b by ring]
  ring

theorem integral_besselMellinGaussian_outer (a l : ℝ) (hla : l<a+1) :
    (∫ b : ℝ in Ioi 0,b^((a+l+1)/2-1)*(2*b)^(-(a+1))*Real.exp (-1/(4*b)))=
      (2:ℝ)^(-l)*Real.Gamma ((a-l+1)/2) := by
  calc
    _ = (2:ℝ)^(-(a+1))*(∫ b : ℝ in Ioi 0,b^(-((a-l+1)/2)-1)*Real.exp (-(1/4:ℝ)/b)) := by
      rw [←integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi (fun b hb => besselMellinGaussian_outer_integrand a l b hb)
    _ = (2:ℝ)^(-(a+1))*((1/4:ℝ)^(-((a-l+1)/2))*Real.Gamma ((a-l+1)/2)) := by
      rw [integral_inverseGamma _ _ (by linarith) (by norm_num)]
    _ = _ := by
      have hp : (1/4:ℝ)^(-((a-l+1)/2))=(2:ℝ)^(a-l+1) := by
        rw [show (1/4:ℝ)=(2:ℝ)^(-2:ℝ) by norm_num,←Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
        congr 1
        ring
      rw [hp,←mul_assoc,←Real.rpow_add (by norm_num : (0:ℝ)<2)]
      congr 2
      ring

/-- Exact absolutely convergent Mellin transform of the actual single
Bessel J. All Gaussian, Fubini and Gamma-integral inputs are proved. -/
theorem integral_besselMellin (a l : ℝ) (ha : 0<a) (hl : 1/2<l) (hla : l<a+1) :
    (∫ x : ℝ in Ioi 0,x^(-l)*realBesselJ a x)=
      (2:ℝ)^(-l)*Real.Gamma ((a-l+1)/2)/Real.Gamma ((a+l+1)/2) := by
  have hu : 0<(a+l+1)/2 := by linarith
  have hi := integrable_besselMellinGaussianKernel a l ha hl hla
  have he : Real.Gamma ((a+l+1)/2)*(∫ x : ℝ in Ioi 0,x^(-l)*realBesselJ a x)=
      (2:ℝ)^(-l)*Real.Gamma ((a-l+1)/2) := by
    calc
      _ = ∫ x : ℝ in Ioi 0,∫ b : ℝ in Ioi 0,besselMellinGaussianKernel a l (x,b) := by
        rw [←integral_const_mul]
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        have hr := integral_besselMellinGaussian_kernel_right a l x hu hx
        change Real.Gamma ((a+l+1)/2)*(x^(-l)*realBesselJ a x)=
          (∫ b : ℝ in Ioi 0,besselMellinGaussianKernel a l (x,b))
        rw [hr]
        ring
      _ = ∫ b : ℝ in Ioi 0,∫ x : ℝ in Ioi 0,besselMellinGaussianKernel a l (x,b) :=
        integral_integral_swap hi
      _ = ∫ b : ℝ in Ioi 0,b^((a+l+1)/2-1)*(2*b)^(-(a+1))*Real.exp (-1/(4*b)) :=
        setIntegral_congr_fun measurableSet_Ioi (fun b hb => integral_besselMellinGaussian_kernel_left a l b ha hb)
      _ = _ := integral_besselMellinGaussian_outer a l hla
  apply (eq_div_iff (Real.Gamma_pos_of_pos hu).ne').mpr
  linear_combination he

/-- A concrete classical Bessel integral, on every positive real order. -/
theorem integral_besselMellin_one (a : ℝ) (ha : 0<a) :
    (∫ x : ℝ in Ioi 0,x^(-1:ℝ)*realBesselJ a x)=1/a := by
  have h := integral_besselMellin a 1 ha (by norm_num) (by linarith)
  have hg := Real.Gamma_add_one (show a/2≠0 by positivity)
  rw [show (a-1+1)/2=a/2 by ring,show (a+1+1)/2=a/2+1 by ring,hg] at h
  rw [h]
  norm_num only [Real.rpow_neg_one]
  have hG : Real.Gamma (a/2)≠0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp

end CauchyMoments
end
