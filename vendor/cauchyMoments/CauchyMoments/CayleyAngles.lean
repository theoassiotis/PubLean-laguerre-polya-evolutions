module
public import CauchyMoments.CayleyScalar
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Scalar Cayley phases, principal angles and the literal tangent/secant moment summand. -/

public section
noncomputable section
namespace CauchyMoments

theorem cos_two_arctan (x : ℝ) : Real.cos (2*Real.arctan x)=(1-x^2)/(1+x^2) := by
  rw [Real.cos_two_mul,Real.cos_sq_arctan]
  have hx : (1+x^2:ℝ)≠0 := by positivity
  field_simp
  ring

theorem sin_two_arctan (x : ℝ) : Real.sin (2*Real.arctan x)=2*x/(1+x^2) := by
  rw [Real.sin_two_mul,Real.sin_arctan,Real.cos_arctan]
  have hs : Real.sqrt (1+x^2)≠0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsq := Real.sq_sqrt (show (0:ℝ)≤1+x^2 by positivity)
  field_simp
  rw [hsq]

theorem scalarCayley_eq_exp_arctan (x : ℝ) :
    scalarCayley x=Complex.exp (((2*Real.arctan x:ℝ):ℂ)*Complex.I) := by
  apply (div_eq_iff (scalarCayley_denominator_ne_zero x)).mpr
  rw [Complex.exp_ofReal_mul_I,cos_two_arctan,sin_two_arctan]
  have hx : ((1+x^2:ℝ):ℂ)≠0 := by exact_mod_cast (by positivity : (1+x^2:ℝ)≠0)
  push_cast at hx ⊢
  field_simp
  ring_nf
  norm_num [Complex.I_sq]
  ring

theorem cayleyAngle_mem_Ioo (x : ℝ) : -Real.pi<2*Real.arctan x ∧ 2*Real.arctan x<Real.pi := by
  have h := Real.arctan_mem_Ioo x
  constructor <;> linarith only [h.1,h.2]

theorem cayleyAngle_sec_sq (x : ℝ) :
    (Real.cos ((2*Real.arctan x)/2)^2)⁻¹=1+x^2 := by
  rw [show (2*Real.arctan x)/2=Real.arctan x by ring,Real.cos_sq_arctan,one_div,inv_inv]

theorem abs_cpow_moment_factor (x : ℝ) (k : ℂ) (hk : -1/2<k.re) :
    (((|x|:ℝ):ℂ)^(2*k+2)+((|x|:ℝ):ℂ)^(2*k))=
      ((|x|:ℝ):ℂ)^(2*k)*((1+x^2:ℝ):ℂ) := by
  by_cases hx : x=0
  · have hne : 2*k+2≠0 := by
      intro he
      have hr := congrArg Complex.re he
      norm_num at hr
      linarith
    rw [hx,abs_zero,Complex.ofReal_zero,Complex.zero_cpow hne]
    norm_num
  · have ha : ((|x|:ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hx)
    rw [Complex.cpow_add _ _ ha,Complex.cpow_two,←Complex.ofReal_pow,sq_abs]
    push_cast
    ring

theorem cayleyAngle_source_observable (x : ℝ) (k : ℂ) (hk : -1/2<k.re) :
    (((|x|:ℝ):ℂ)^(2*k+2)+((|x|:ℝ):ℂ)^(2*k))=
      ((|Real.tan ((2*Real.arctan x)/2)|:ℝ):ℂ)^(2*k)*
        (((Real.cos ((2*Real.arctan x)/2)^2)⁻¹:ℝ):ℂ) := by
  rw [cayleyAngle_sec_sq,show (2*Real.arctan x)/2=Real.arctan x by ring,Real.tan_arctan]
  exact abs_cpow_moment_factor x k hk

theorem arctan_tan_half_principal (theta : ℝ) (htheta : -Real.pi<theta ∧ theta<Real.pi) :
    2*Real.arctan (Real.tan (theta/2))=theta := by
  rw [Real.arctan_tan (by linarith only [htheta.1]) (by linarith only [htheta.2])]
  ring

theorem scalarCayley_tan_half_principal (theta : ℝ) (htheta : -Real.pi<theta ∧ theta<Real.pi) :
    scalarCayley (Real.tan (theta/2))=Complex.exp ((theta:ℂ)*Complex.I) := by
  rw [scalarCayley_eq_exp_arctan,arctan_tan_half_principal theta htheta]

theorem principalAngle_source_observable (theta : ℝ) (htheta : -Real.pi<theta ∧ theta<Real.pi)
    (k : ℂ) (hk : -1/2<k.re) :
    (((|Real.tan (theta/2)|:ℝ):ℂ)^(2*k+2)+((|Real.tan (theta/2)|:ℝ):ℂ)^(2*k))=
      ((|Real.tan (theta/2)|:ℝ):ℂ)^(2*k)*(((Real.cos (theta/2)^2)⁻¹:ℝ):ℂ) := by
  have he := cayleyAngle_source_observable (Real.tan (theta/2)) k hk
  rwa [arctan_tan_half_principal theta htheta] at he

end CauchyMoments
end
