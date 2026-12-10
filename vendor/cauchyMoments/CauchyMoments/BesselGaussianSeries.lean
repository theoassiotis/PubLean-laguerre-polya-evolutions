module
public import CauchyMoments.BesselProductIntegrability
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The literal actual real Bessel series under a Gaussian weight. -/

public section
noncomputable section
open MeasureTheory Set
namespace CauchyMoments

theorem realBesselJ_eq_series (a x : ℝ) (hx : 0<x) :
    realBesselJ a x=(x/2)^a*∑' n : ℕ,
      (1/((n.factorial:ℝ)*Real.Gamma (a+1+(n:ℝ))))*(-(x/2)^2)^n := by
  apply Complex.ofReal_injective
  rw [realBesselJ_coe a x hx,Complex.besselJ]
  have hp : ((x:ℂ)/2)^(a:ℂ)=(((x/2)^a:ℝ):ℂ) := by
    rw [←Complex.ofReal_ofNat,←Complex.ofReal_div,Complex.ofReal_cpow (by positivity : (0:ℝ)≤x/2)]
  have ha : (a:ℂ)+1=((a+1:ℝ):ℂ) := by push_cast; rfl
  have hz : -((x:ℂ)/2)^2=((-(x/2)^2:ℝ):ℂ) := by push_cast; rfl
  rw [hp,ha,hz,regularized0F1_real,←Complex.ofReal_mul]

@[expose] def gaussianBesselSeriesTerm (a b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ((-1:ℝ)^n/((2:ℝ)^a*4^n*(n.factorial:ℝ)*Real.Gamma (a+1+(n:ℝ))))*
    (x^(2*a+2*(n:ℝ)+1)*Real.exp (-b*x^2))

theorem gaussianBessel_integrand_eq_tsum (a b x : ℝ) (hx : 0<x) :
    x^(a+1)*Real.exp (-b*x^2)*realBesselJ a x=
      ∑' n : ℕ,gaussianBesselSeriesTerm a b n x := by
  rw [realBesselJ_eq_series a x hx,←mul_assoc,←tsum_mul_left]
  apply tsum_congr
  intro n
  have hpow : x^(2*a+2*(n:ℝ)+1)=x^(a+1)*x^a*x^(2*n) := by
    rw [show 2*a+2*(n:ℝ)+1=(a+1)+a+((2*n:ℕ):ℝ) by push_cast; ring,
      Real.rpow_add hx,Real.rpow_add hx,Real.rpow_natCast]
  have hn : (-(x/2)^2)^n=(-1:ℝ)^n*x^(2*n)/(4:ℝ)^n := by
    rw [neg_pow,div_pow,div_pow,←pow_mul]
    norm_num only [show (2:ℝ)^2=4 by norm_num]
    ring
  unfold gaussianBesselSeriesTerm
  rw [hpow,hn,Real.div_rpow hx.le (by norm_num : (0:ℝ)≤2)]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end CauchyMoments
end
