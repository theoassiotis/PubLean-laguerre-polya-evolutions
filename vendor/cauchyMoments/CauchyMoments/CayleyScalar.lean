module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Scalar Cayley transform and the positive circular weight

The source convention is c(x)=(i-x)/(i+x). It has unit norm and inverse
x=i(1-c)/(1+c). In particular |1+c(x)|^2=4/(1+x^2), identifying the positive
circular-Jacobi weight. A bare 1+U^2 does not have this transformation law.
-/

public section
noncomputable section
namespace CauchyMoments

@[expose] def scalarCayley (x : ℝ) : ℂ := (Complex.I-(x:ℂ))/(Complex.I+(x:ℂ))

theorem scalarCayley_denominator_ne_zero (x : ℝ) : Complex.I+(x:ℂ)≠0 := by
  intro h
  have hi := congrArg Complex.im h
  norm_num at hi

theorem scalarCayley_normSq (x : ℝ) : Complex.normSq (scalarCayley x)=1 := by
  unfold scalarCayley
  rw [Complex.normSq_div]
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.add_re,Complex.sub_im,Complex.add_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im]
  have hx : (1+x^2:ℝ)≠0 := by positivity
  field_simp [hx,show x^2+1=1+x^2 by ring]
  ring

theorem scalarCayley_norm (x : ℝ) : ‖scalarCayley x‖=1 := by
  have h := scalarCayley_normSq x
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith only [h,norm_nonneg (scalarCayley x)]

theorem one_add_scalarCayley (x : ℝ) :
    1+scalarCayley x=(2*Complex.I)/(Complex.I+(x:ℂ)) := by
  unfold scalarCayley
  field_simp [scalarCayley_denominator_ne_zero x]
  ring

theorem one_add_scalarCayley_ne_zero (x : ℝ) : 1+scalarCayley x≠0 := by
  rw [one_add_scalarCayley]
  exact div_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (scalarCayley_denominator_ne_zero x)

theorem scalarCayley_inverse_identity (x : ℝ) :
    Complex.I*(1-scalarCayley x)/(1+scalarCayley x)=(x:ℂ) := by
  rw [one_add_scalarCayley]
  unfold scalarCayley
  field_simp [scalarCayley_denominator_ne_zero x,Complex.I_ne_zero]
  ring_nf

theorem normSq_one_add_scalarCayley (x : ℝ) :
    Complex.normSq (1+scalarCayley x)=4/(1+x^2) := by
  rw [one_add_scalarCayley,Complex.normSq_div]
  norm_num [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]
  ring

theorem scalarCayley_injective : Function.Injective scalarCayley := by
  intro x y hxy
  have he := congrArg (fun z : ℂ => Complex.I*(1-z)/(1+z)) hxy
  rw [scalarCayley_inverse_identity,scalarCayley_inverse_identity] at he
  exact Complex.ofReal_injective he

end CauchyMoments
end
