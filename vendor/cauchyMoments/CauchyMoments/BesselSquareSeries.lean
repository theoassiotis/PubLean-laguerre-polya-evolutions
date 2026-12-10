module
public import CauchyMoments.BesselSquareCoefficients
public import CauchyMoments.BesselRecurrence
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! An absolutely convergent series for the square of the actual real Bessel function. -/

public section
noncomputable section
open Finset
namespace CauchyMoments

theorem summable_real_regularized0F1 (a z : ℝ) :
    Summable (fun n : ℕ => (1/((n.factorial:ℝ)*Real.Gamma (a+(n:ℝ))))*z^n) := by
  apply Complex.summable_ofReal.mp
  have h := summable_regularized0F1 (a:ℂ) (z:ℂ)
  apply h.congr
  intro n
  simp only [Complex.regularizedHGFunCoeff,Multiset.map_zero,Multiset.prod_zero,
    Multiset.map_singleton,Multiset.prod_singleton,Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_pow,Complex.ofReal_natCast,←Complex.Gamma_ofReal,
    Complex.ofReal_add]

theorem summable_norm_real_regularized0F1 (a z : ℝ) (ha : 0<a) :
    Summable (fun n : ℕ => ‖(1/((n.factorial:ℝ)*Real.Gamma (a+(n:ℝ))))*z^n‖) := by
  apply (summable_real_regularized0F1 a |z|).congr
  intro n
  rw [Real.norm_eq_abs,abs_mul,abs_pow,
    abs_of_pos (by positivity : 0<1/((n.factorial:ℝ)*Real.Gamma (a+(n:ℝ))))]

theorem realBesselJ_sq_eq_convolution_series (a x : ℝ) (ha : 0<a) (hx : 0<x) :
    (realBesselJ a x)^2=(x/2)^(2*a)*∑' n : ℕ,
      (∑ ij ∈ antidiagonal n,
        (1/((ij.1.factorial:ℝ)*Real.Gamma (a+1+(ij.1:ℝ))))*
        (1/((ij.2.factorial:ℝ)*Real.Gamma (a+1+(ij.2:ℝ)))))*(-(x/2)^2)^n := by
  have hs := summable_norm_real_regularized0F1 (a+1) (-(x/2)^2) (by linarith)
  have he := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs hs
  rw [realBesselJ_eq_series a x hx,pow_two]
  calc
    _ = ((x/2)^a*(x/2)^a)*
        ((∑' n : ℕ,(1/((n.factorial:ℝ)*Real.Gamma (a+1+(n:ℝ))))*(-(x/2)^2)^n)*
         (∑' n : ℕ,(1/((n.factorial:ℝ)*Real.Gamma (a+1+(n:ℝ))))*(-(x/2)^2)^n)) := by ring
    _ = _ := by
      rw [←Real.rpow_add (by positivity : 0<x/2),show a+a=2*a by ring,he]
      congr 1
      apply tsum_congr
      intro n
      rw [sum_mul]
      apply sum_congr rfl
      intro ij hij
      have hn : ij.1+ij.2=n := mem_antidiagonal.mp hij
      rw [←hn,pow_add]
      ring

/-- The evaluated finite Cauchy coefficients give the actual square
series in the Gamma-duplication form needed for the Sonine integral. -/
theorem realBesselJ_sq_eq_sonine_series (a x : ℝ) (ha : 0<a) (hx : 0<x) :
    (realBesselJ a x)^2=∑' n : ℕ,
      (x^(2*a)*(-(x^2))^n/((n.factorial:ℝ)*Real.Gamma (2*a+(n:ℝ)+1)))*
        (Real.Gamma (a+(n:ℝ)+1/2)/(Real.sqrt Real.pi*Real.Gamma (a+(n:ℝ)+1))) := by
  rw [realBesselJ_sq_eq_convolution_series a x ha hx,←tsum_mul_left]
  apply tsum_congr
  intro n
  rw [besselSquare_coefficient_convolution a ha n,besselSquare_coefficient_duplication a ha n]
  have hp : (2:ℝ)^(2*a+2*(n:ℝ))=(2:ℝ)^(2*a)*4^n := by
    rw [Real.rpow_add (by norm_num : (0:ℝ)<2),
      show 2*(n:ℝ)=((2*n:ℕ):ℝ) by push_cast; ring,Real.rpow_natCast,pow_mul]
    norm_num only [show (2:ℝ)^2=4 by norm_num]
  have hn : (-(x/2)^2)^n=(-(x^2))^n/(4:ℝ)^n := by
    rw [←div_pow]
    congr 1
    ring
  rw [hp,Real.div_rpow hx.le (by norm_num : (0:ℝ)≤2),hn]
  have h2 : (2:ℝ)^(2*a)≠0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  field_simp

end CauchyMoments
end
