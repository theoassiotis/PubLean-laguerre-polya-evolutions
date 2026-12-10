module
public import CauchyMoments.BesselSquareSeries
public import CauchyMoments.RealQuadraticPower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The literal half-line Sonine integrand expanded as an actual entire Bessel series. -/

public section
noncomputable section
open MeasureTheory Set
namespace CauchyMoments

@[expose] def sonineBesselSeriesTerm (a x : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (x^(2*a)*(-(x^2))^n/((n.factorial:ℝ)*Real.Gamma (2*a+1+(n:ℝ))))*
    (1+t^2)^(-a-(n:ℝ)-1)

theorem sonineBessel_series_monomial (a x w : ℝ) (n : ℕ) (hx : 0<x) (hw : 0<w) :
    w^(-1:ℝ)*((x*w^(-(1/2:ℝ)))^(2*a)*
      ((1/((n.factorial:ℝ)*Real.Gamma (2*a+1+(n:ℝ))))*(-(x*w^(-(1/2:ℝ)))^2)^n))=
      (x^(2*a)*(-(x^2))^n/((n.factorial:ℝ)*Real.Gamma (2*a+1+(n:ℝ))))*w^(-a-(n:ℝ)-1) := by
  have hp : (x*w^(-(1/2:ℝ)))^(2*a)=x^(2*a)*w^(-a) := by
    rw [Real.mul_rpow hx.le (Real.rpow_nonneg hw.le _),←Real.rpow_mul hw.le]
    congr 1
    congr 1
    ring
  have hq : (w^(-(1/2:ℝ)))^2=w^(-1:ℝ) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hw.le]
    congr 1
    norm_num
  have hn : (-(x*w^(-(1/2:ℝ)))^2)^n=(-(x^2))^n*w^(-(n:ℝ)) := by
    rw [show -(x*w^(-(1/2:ℝ)))^2=(-(x^2))*(w^(-(1/2:ℝ)))^2 by ring,
      mul_pow,hq,←Real.rpow_natCast (w^(-1:ℝ)) n,←Real.rpow_mul hw.le]
    congr 1
    congr 1
    ring
  rw [hp,hn]
  have he : w^(-a-(n:ℝ)-1)=w^(-1:ℝ)*w^(-a)*w^(-(n:ℝ)) := by
    rw [←Real.rpow_add hw,←Real.rpow_add hw]
    congr 1
    ring
  rw [he]
  ring

/-- Exact series of the actual single-Bessel integrand in the half-line
Sonine square representation. -/
theorem sonineBessel_integrand_eq_tsum (a x t : ℝ) (hx : 0<x) :
    (1+t^2)^(-1:ℝ)*realBesselJ (2*a) (2*x*(1+t^2)^(-(1/2:ℝ)))=
      ∑' n : ℕ,sonineBesselSeriesTerm a x n t := by
  have hw : 0<1+t^2 := by positivity
  have hz : 0<2*x*(1+t^2)^(-(1/2:ℝ)) := by positivity
  rw [realBesselJ_eq_series (2*a) _ hz,
    show 2*x*(1+t^2)^(-(1/2:ℝ))/2=x*(1+t^2)^(-(1/2:ℝ)) by ring,
    ←tsum_mul_left,←tsum_mul_left]
  apply tsum_congr
  intro n
  exact sonineBessel_series_monomial a x (1+t^2) n hx hw

end CauchyMoments
end
