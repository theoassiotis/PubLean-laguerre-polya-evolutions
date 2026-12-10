module
public import CauchyMoments.HahnComplex
public import CauchyMoments.PolynomialShiftRoots
import CauchyMoments.HahnDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Real zeros of the literal continuous-Hahn polynomials

The already proved difference equation supplies the complex two-shift root
balance. The maximal-root comparison bounds every exponent-variable root
by Re(k) <= -1; the already proved reflection supplies the reverse bound.
The exact source affine/phase bridge then shows every continuous-Hahn root
has zero imaginary part. This proof uses neither a supplied orthogonality
statement nor an assumed real-rootedness theorem.
-/

public section
noncomputable section
open Polynomial
namespace CauchyMoments

theorem realHahnPolynomial_complex_root_balance (s : ℝ) (hs : 0<s) (n : ℕ) (z : ℂ)
    (hz : ((realHahnPolynomial s hs n).map Complex.ofRealHom).eval z=0) :
    ((z+1)+1)*((z+1)+((s+1/2:ℝ):ℂ))*
      ((realHahnPolynomial s hs n).map Complex.ofRealHom).eval (z+1)+
    ((z+1)-1)*((z+1)-((s+1/2:ℝ):ℂ))*
      ((realHahnPolynomial s hs n).map Complex.ofRealHom).eval (z-1)=0 := by
  have h := congrArg (fun q : ℝ[X] => (q.map Complex.ofRealHom).eval z)
    (differenceOperator_realHahnPolynomial s hs n)
  simp only [differenceOperator,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,
    Polynomial.map_comp,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_ofNat,
    Polynomial.map_C,Polynomial.map_one,Polynomial.map_zero,
    eval_sub,eval_add,eval_mul,eval_comp,eval_C,eval_pow,eval_X,eval_ofNat,eval_one,eval_zero,
    Complex.ofRealHom_eq_coe,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_natCast,
    hz,mul_zero,sub_zero] at h
  simp only [Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  linear_combination (1/4:ℂ)*h

theorem realHahnPolynomial_complex_root_re (s : ℝ) (hs : 0<s) (n : ℕ) (z : ℂ)
    (hz : ((realHahnPolynomial s hs n).map Complex.ofRealHom).eval z=0) : z.re=-1 := by
  have hp : (realHahnPolynomial s hs n).map Complex.ofRealHom≠0 :=
    Polynomial.map_ne_zero (realHahnPolynomial_ne_zero s hs n)
  have hbound := root_re_le_neg_one_of_shift_balance (s+1/2) (by linarith only [hs])
    ((realHahnPolynomial s hs n).map Complex.ofRealHom) hp
    (realHahnPolynomial_complex_root_balance s hs n)
  have hright := hbound z hz
  have href := congrArg (fun q : ℝ[X] => (q.map Complex.ofRealHom).eval z)
    (realHahnPolynomial_reflection s hs n)
  simp only [Polynomial.map_comp,Polynomial.map_sub,Polynomial.map_neg,Polynomial.map_X,
    Polynomial.map_ofNat,Polynomial.map_mul,Polynomial.map_C,eval_comp,eval_sub,eval_neg,
    eval_X,eval_ofNat,eval_mul,eval_C,hz,mul_zero] at href
  have hleft := hbound (-z-2) href
  norm_num [Complex.sub_re,Complex.neg_re] at hleft
  linarith only [hright,hleft]

/-- Every complex root of the source continuous-Hahn polynomial is real. -/
theorem continuousHahn_root_im_eq_zero (s : ℝ) (hs : 0<s) (n : ℕ) (z : ℂ)
    (hz : (continuousHahn s hs n).eval z=0) : z.im=0 := by
  rw [continuousHahn_eq_realHahn_comp,eval_mul,eval_C,eval_comp] at hz
  have hphase : Complex.I^n≠0 := pow_ne_zero n Complex.I_ne_zero
  have hroot : ((realHahnPolynomial s hs n).map Complex.ofRealHom).eval (Complex.I*z-1)=0 := by
    simpa only [eval_sub,eval_mul,eval_C,eval_X,eval_one] using
      (mul_eq_zero.mp hz).resolve_left hphase
  have hline := realHahnPolynomial_complex_root_re s hs n (Complex.I*z-1) hroot
  simp only [Complex.sub_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.one_re,
    zero_mul,one_mul,zero_sub] at hline
  linarith only [hline]

theorem continuousHahn_mem_roots_isReal (s : ℝ) (hs : 0<s) (n : ℕ) (z : ℂ)
    (hz : z ∈ (continuousHahn s hs n).roots) : ∃ x : ℝ,z=(x:ℂ) := by
  refine ⟨z.re,?_⟩
  apply Complex.ext
  · rfl
  · simpa only [Complex.ofReal_im] using continuousHahn_root_im_eq_zero s hs n z
      ((Polynomial.mem_roots (continuousHahn_ne_zero s hs n)).mp hz)

end CauchyMoments
end
