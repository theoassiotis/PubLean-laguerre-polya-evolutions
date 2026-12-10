module
public import CauchyMoments.BesselDerivatives
public import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Linarith

/-! The real-valued positive-argument Bessel J and its actual derivative. -/

public section
noncomputable section
open Complex FormalMultilinearSeries
namespace CauchyMoments

theorem regularized0F1_real (a x : ℝ) :
    Complex.regularizedHGFun 0 {(a:ℂ)} (x:ℂ)=
      ((∑' n : ℕ, (1/((n.factorial:ℝ)*Real.Gamma (a+(n:ℝ))))*x^n : ℝ):ℂ) := by
  unfold Complex.regularizedHGFun Complex.regularizedHGFunSeries
  rw [FormalMultilinearSeries.sum,Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  simp only [FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,Complex.regularizedHGFunCoeff,
    Multiset.map_zero,Multiset.prod_zero,Multiset.map_singleton,Multiset.prod_singleton,
    Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_pow,
    Complex.ofReal_natCast,←Complex.Gamma_ofReal,Complex.ofReal_add]

theorem besselJ_real (a x : ℝ) (hx : 0<x) :
    ((Complex.besselJ (a:ℂ) (x:ℂ)).re:ℂ)=Complex.besselJ (a:ℂ) (x:ℂ) := by
  have hp : ((x:ℂ)/2)^(a:ℂ)=(((x/2)^a:ℝ):ℂ) := by
    rw [←Complex.ofReal_ofNat,←Complex.ofReal_div,Complex.ofReal_cpow (by positivity : (0:ℝ)≤x/2)]
  have ha : (a:ℂ)+1=((a+1:ℝ):ℂ) := by push_cast; rfl
  have hz : -((x:ℂ)/2)^2=((-(x/2)^2:ℝ):ℂ) := by push_cast; rfl
  unfold Complex.besselJ
  rw [hp,ha,hz,regularized0F1_real]
  simp only [←Complex.ofReal_mul,Complex.ofReal_re]

/-- The real Bessel function, with equality to Mathlib's actual complex J
proved at every positive real argument. -/
@[expose] def realBesselJ (a x : ℝ) : ℝ := (Complex.besselJ (a:ℂ) (x:ℂ)).re

theorem realBesselJ_coe (a x : ℝ) (hx : 0<x) :
    (realBesselJ a x:ℂ)=Complex.besselJ (a:ℂ) (x:ℂ) := besselJ_real a x hx

theorem hasDerivAt_realBesselJ (a x : ℝ) (hx : 0<x) :
    HasDerivAt (realBesselJ a) (a/x*realBesselJ a x-realBesselJ (a+1) x) x := by
  unfold realBesselJ
  have h := (hasDerivAt_besselJ (a:ℂ) (x:ℂ) (Complex.ofReal_mem_slitPlane.mpr hx)).real_of_complex
  simpa only [Complex.sub_re,←Complex.ofReal_div,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.ofReal_add,Complex.ofReal_one] using h

end CauchyMoments
end
