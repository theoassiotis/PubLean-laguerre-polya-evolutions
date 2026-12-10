module
public import CauchyMoments.RealBessel
public import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Exact Gaussian monomial integrals and normalization of the actual Bessel-series terms. -/

public section
noncomputable section
open MeasureTheory Set
namespace CauchyMoments

theorem integral_gaussianBesselMonomial (a b : ℝ) (n : ℕ) (ha : 0<a) (hb : 0<b) :
    (∫ x : ℝ in Ioi 0,x^(2*a+2*(n:ℝ)+1)*Real.exp (-b*x^2))=
      b^(-(a+1+(n:ℝ)))*(1/2:ℝ)*Real.Gamma (a+1+(n:ℝ)) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2*a+2*(n:ℝ)+1)
    (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) n; linarith) hb
  rw [show -(2*a+2*(n:ℝ)+1+1)/2=-(a+1+(n:ℝ)) by ring,
    show (2*a+2*(n:ℝ)+1+1)/2=a+1+(n:ℝ) by ring] at h
  simpa only [Real.rpow_two] using h

theorem gaussianBessel_integrated_coefficient (a b r : ℝ) (n : ℕ) (ha : 0<a) (hb : 0<b) :
    (r/((2:ℝ)^a*4^n*(n.factorial:ℝ)*Real.Gamma (a+1+(n:ℝ))))*
      (b^(-(a+1+(n:ℝ)))*(1/2:ℝ)*Real.Gamma (a+1+(n:ℝ)))=
      (2*b)^(-(a+1))*((r/(4*b)^n)/(n.factorial:ℝ)) := by
  have hg : Real.Gamma (a+1+(n:ℝ))≠0 :=
    (Real.Gamma_pos_of_pos (by have := Nat.cast_nonneg (α := ℝ) n; linarith)).ne'
  have hn : (n.factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
  have ht : (2:ℝ)^a≠0 := (Real.rpow_pos_of_pos (by norm_num) a).ne'
  have hp : b^(-(a+1+(n:ℝ)))=b^(-(a+1))*(b^n)⁻¹ := by
    rw [show -(a+1+(n:ℝ))=-(a+1)+(-(n:ℝ)) by ring,Real.rpow_add hb,
      Real.rpow_neg hb.le (n:ℝ),Real.rpow_natCast]
  have htwo : (2:ℝ)^(-(a+1))=((2:ℝ)^a*2)⁻¹ := by
    rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2),Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one]
  rw [hp,Real.mul_rpow (by norm_num : (0:ℝ)≤2) hb.le,htwo,mul_pow]
  field_simp

end CauchyMoments
end
