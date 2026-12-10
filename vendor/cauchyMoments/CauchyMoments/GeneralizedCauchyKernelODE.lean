module
public import CauchyMoments.GeneralizedCauchyRational
public import CauchyMoments.PseudoJacobiProductODE
import Mathlib.Tactic.Linarith

/-! Coefficientwise rational continuation of the actual finite kernel ODE to s > -1/2. -/

public section
noncomputable section
open Polynomial
namespace CauchyMoments

theorem RationalPolynomialOnPositive.derivative {P : PositiveParameter → ℝ[X]}
    (hP : RationalPolynomialOnPositive P) :
    RationalPolynomialOnPositive (fun t => (P t).derivative) := by
  intro d
  simpa only [coeff_derivative,Nat.cast_add,Nat.cast_one] using (hP (d+1)).mul_const ((d+1:ℕ):ℝ)

theorem rationalPolynomialOnPositive_generalizedCauchyScaledKernel_ode (N : ℕ) (hN : 0<N) :
    RationalPolynomialOnPositive (fun t : PositiveParameter =>
      pseudoJacobiKernelDifferentialOperator (t.val-1/2) N (generalizedCauchyScaledKernel N hN t)) := by
  have ht := RationalOnPositive.parameter.sub (RationalOnPositive.const (1/2))
  have hA := ht.add (RationalOnPositive.const (N:ℝ))
  have hB := (RationalOnPositive.const (N:ℝ)).mul
    ((RationalOnPositive.const (N:ℝ)).add (ht.const_mul 2))
  have hK := rationalPolynomialOnPositive_generalizedCauchyScaledKernel N hN
  have h1 := (RationalOnPositive.const 8).sub (hA.const_mul 6)
  have h2 := ((hB.const_mul 4).sub (hA.const_mul 6)).add (RationalOnPositive.const 6)
  have h3 := ((((hA.pow 2).const_mul 12).sub (hA.const_mul 26)).add
    (RationalOnPositive.const 14)).sub ((ht.pow 2).const_mul 4)
  have h4 := ((((RationalOnPositive.const 1).sub (hA.const_mul 2)).const_mul 4).mul
    (RationalOnPositive.const ((N:ℝ)-1))).mul
      (((RationalOnPositive.const (N:ℝ)).add (ht.const_mul 2)).sub (RationalOnPositive.const 1))
  exact (((RationalPolynomialOnPositive.const ((1+X^2)^2)).mul hK.derivative.derivative.derivative).add
    ((((RationalPolynomialOnPositive.C h1).mul RationalPolynomialOnPositive.X).mul
      (RationalPolynomialOnPositive.const (1+X^2))).mul hK.derivative.derivative)).add
    ((((RationalPolynomialOnPositive.C h2).add ((RationalPolynomialOnPositive.C h3).mul
      (RationalPolynomialOnPositive.const (X^2)))).mul hK.derivative)) |>.add
        (((RationalPolynomialOnPositive.C h4).mul RationalPolynomialOnPositive.X).mul hK)

theorem generalizedCauchyKernelPolynomial_ode (s : ℝ) (N : ℕ) (hs : -1/2<s) :
    pseudoJacobiKernelDifferentialOperator s N (generalizedCauchyKernelPolynomial s N hs)=0 := by
  by_cases hN : N=0
  · subst N
    have hzero : generalizedCauchyKernelPolynomial s 0 hs=0 := by
      exact Finset.sum_eq_zero (fun j _ => Fin.elim0 j)
    simp [hzero,pseudoJacobiKernelDifferentialOperator]
  have hpos : 0<N := Nat.pos_of_ne_zero hN
  have heq := RationalPolynomialOnPositive.eq_of_eq_above_three
    (rationalPolynomialOnPositive_generalizedCauchyScaledKernel_ode N hpos)
    (RationalPolynomialOnPositive.const 0) (by
      intro t ht
      have hspos : 0<t.val-1/2 := by linarith
      rw [generalizedCauchyScaledKernel,pseudoJacobiKernelDifferentialOperator_C_mul,
        generalizedCauchyKernelPolynomial_eq_positive _ _ hspos,
        pseudoJacobiKernelPolynomial_ode_of_pos _ _ hspos hpos,mul_zero])
  have he := heq ⟨s+1/2,by linarith⟩
  simp only [generalizedCauchyScaledKernel,add_sub_cancel_right] at he
  rw [pseudoJacobiKernelDifferentialOperator_C_mul] at he
  exact (mul_eq_zero.mp he).resolve_left
    (fun hc => (generalizedCauchyReferenceNorm_pos s N hs hpos).ne'
      (C_injective (hc.trans (map_zero C).symm)))

end CauchyMoments
end
