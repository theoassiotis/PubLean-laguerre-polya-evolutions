module
public import CauchyMoments.JacobiFallingRatio
public import CauchyMoments.BesselSquareSeries
public import CauchyMoments.MomentHahnIdentification
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The actual entire Bessel limit and its literal reverse-Jacobi coefficients. -/

public section
noncomputable section
open Polynomial
namespace CauchyMoments

@[expose] def jacobiBesselCoefficient (r : ℝ) (j : ℕ) : ℝ :=
  (-1:ℝ)^j/(4^j*(j.factorial:ℝ)*(ascPochhammer ℝ j).eval (r+1/2))

@[expose] def jacobiBesselLimit (r : ℝ) (z : ℂ) : ℂ :=
  (Real.Gamma (r+1/2):ℂ)*Complex.regularizedHGFun 0 {((r+1/2:ℝ):ℂ)} (-(z/2)^2)

theorem jacobiBesselCoefficient_eq_gamma (r : ℝ) (hr : 0<r) (j : ℕ) :
    jacobiBesselCoefficient r j=
      Real.Gamma (r+1/2)*((-1:ℝ)^j/(4^j*(j.factorial:ℝ)*Real.Gamma (r+1/2+(j:ℝ)))) := by
  rw [jacobiBesselCoefficient,Real_Gamma_add_nat_of_pos _ (by linarith)]
  have hg : Real.Gamma (r+1/2)≠0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp

theorem summable_jacobiBesselCoefficient (r R : ℝ) (hr : 0<r) :
    Summable (fun j : ℕ => |jacobiBesselCoefficient r j| * |R|^(2*j)) := by
  have h := (summable_norm_real_regularized0F1 (r+1/2) (R^2/4) (by linarith)).mul_left (Real.Gamma (r+1/2))
  apply h.congr
  intro j
  rw [jacobiBesselCoefficient_eq_gamma r hr j,abs_mul,
    abs_of_pos (Real.Gamma_pos_of_pos (by linarith))]
  simp only [Real.norm_eq_abs,abs_mul,abs_div,abs_pow,abs_neg,abs_one,one_pow,
    abs_of_pos (by norm_num : (0:ℝ)<4),abs_of_pos (by exact_mod_cast Nat.factorial_pos j : 0<(j.factorial:ℝ)),
    abs_of_pos (Real.Gamma_pos_of_pos (show 0<r+1/2+(j:ℝ) by positivity))]
  rw [div_pow,pow_mul]
  ring

theorem jacobiBesselLimit_eq_tsum (r : ℝ) (hr : 0<r) (z : ℂ) :
    jacobiBesselLimit r z=∑' j : ℕ,(jacobiBesselCoefficient r j:ℂ)*z^(2*j) := by
  rw [jacobiBesselLimit,regularized0F1_eq_tsum,←tsum_mul_left]
  apply tsum_congr
  intro j
  rw [jacobiBesselCoefficient_eq_gamma r hr j]
  simp only [Complex.regularizedHGFunCoeff,Multiset.map_zero,Multiset.prod_zero,
    Multiset.map_singleton,Multiset.prod_singleton]
  have hz : (-(z/2)^2)^j=(-1:ℂ)^j*z^(2*j)/(4:ℂ)^j := by
    rw [neg_pow,div_pow,div_pow,←pow_mul]
    norm_num only [show (2:ℂ)^2=4 by norm_num]
    ring
  rw [hz]
  push_cast
  simp only [←Complex.Gamma_ofReal,Complex.ofReal_add,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_ofNat,Complex.ofReal_natCast]
  ring

theorem jacobiBesselLimit_ofReal (r x : ℝ) (hx : 0<x) :
    jacobiBesselLimit r (x:ℂ)=
      ((Real.Gamma (r+1/2)*(x/2)^(1/2-r)*realBesselJ (r-1/2) x:ℝ):ℂ) := by
  rw [jacobiBesselLimit,realBesselJ_eq_series (r-1/2) x hx,
    show r-1/2+1=r+1/2 by ring]
  have hp : (x/2)^(1/2-r)*(x/2)^(r-1/2)=1 := by
    rw [←Real.rpow_add (by positivity : 0<x/2),show 1/2-r+(r-1/2)=0 by ring,Real.rpow_zero]
  have he (S : ℝ) : Real.Gamma (r+1/2)*(x/2)^(1/2-r)*((x/2)^(r-1/2)*S)=Real.Gamma (r+1/2)*S := by
    calc
      _ = Real.Gamma (r+1/2)*((x/2)^(1/2-r)*(x/2)^(r-1/2))*S := by ring
      _ = _ := by rw [hp,mul_one]
  rw [he]
  have hz : -((x:ℂ)/2)^2=((-(x/2)^2:ℝ):ℂ) := by push_cast; rfl
  rw [hz,regularized0F1_real,Complex.ofReal_mul]

end CauchyMoments
end
