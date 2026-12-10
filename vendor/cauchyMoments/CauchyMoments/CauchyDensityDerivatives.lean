module
public import CauchyMoments.PseudoJacobiProductODE
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Actual derivatives and the exact equation (44) conjugation for real Cauchy-weighted polynomials. -/

public section
noncomputable section
open Polynomial
namespace CauchyMoments

theorem hasDerivAt_cauchyPolynomial (A : ℝ) (p : ℝ[X]) (x : ℝ) :
    HasDerivAt (fun t : ℝ => p.eval t*cauchyWeight A t)
      ((pseudoJacobiShift (-2*A) p).eval x*cauchyWeight (A+1) x) x := by
  have hx : 0<1+x^2 := by positivity
  have hbase : HasDerivAt (fun t : ℝ => 1+t^2) (2*x) x := by
    convert ((hasDerivAt_id x).pow 2).const_add 1 using 1 <;> simp
  have he : cauchyWeight A x=(1+x^2)*cauchyWeight (A+1) x := by
    unfold cauchyWeight
    rw [show -A=1+(-(A+1)) by ring,Real.rpow_add hx,Real.rpow_one]
  have h := (p.hasDerivAt x).mul (hbase.rpow_const (p := -A) (Or.inl hx.ne'))
  convert h using 1
  · rfl
  · simp only [pseudoJacobiShift,eval_add,eval_mul,eval_one,eval_pow,eval_X,eval_C]
    unfold cauchyWeight at he ⊢
    rw [he,show -A-1=-(A+1) by ring]
    ring

@[expose] def cauchyWeightedDerivativePolynomial (A : ℝ) (p : ℝ[X]) : ℕ → ℝ[X]
  | 0 => p
  | n+1 => pseudoJacobiShift (-2*(A+(n:ℝ))) (cauchyWeightedDerivativePolynomial A p n)

theorem iteratedDeriv_cauchyPolynomial (A : ℝ) (p : ℝ[X]) (n : ℕ) :
    iteratedDeriv n (fun x : ℝ => p.eval x*cauchyWeight A x)=
      fun x : ℝ => (cauchyWeightedDerivativePolynomial A p n).eval x*cauchyWeight (A+(n:ℝ)) x := by
  induction n with
  | zero => simp [iteratedDeriv_zero,cauchyWeightedDerivativePolynomial]
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext x
    have h := (hasDerivAt_cauchyPolynomial (A+(n:ℝ)) (cauchyWeightedDerivativePolynomial A p n) x).deriv
    simpa only [cauchyWeightedDerivativePolynomial,Nat.cast_add,Nat.cast_one,add_assoc] using h

theorem cauchyWeight_add_nat (A x : ℝ) (n : ℕ) :
    (1+x^2)^n*cauchyWeight (A+(n:ℝ)) x=cauchyWeight A x := by
  unfold cauchyWeight
  rw [←Real.rpow_natCast,←Real.rpow_add (by positivity : (0:ℝ)<1+x^2)]
  congr 1
  ring

theorem iteratedDeriv_cauchyPolynomial_scaled (A : ℝ) (p : ℝ[X]) (n : ℕ) (x : ℝ) :
    (1+x^2)^n*iteratedDeriv n (fun t : ℝ => p.eval t*cauchyWeight A t) x=
      cauchyWeight A x*(cauchyWeightedDerivativePolynomial A p n).eval x := by
  rw [iteratedDeriv_cauchyPolynomial]
  calc
    _ = (cauchyWeightedDerivativePolynomial A p n).eval x*((1+x^2)^n*cauchyWeight (A+(n:ℝ)) x) := by ring
    _ = _ := by rw [cauchyWeight_add_nat]; ring

theorem contDiff_cauchyPolynomial (A : ℝ) (p : ℝ[X]) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun x : ℝ => p.eval x*cauchyWeight A x) := by
  have hp : ContDiff ℝ n (fun x : ℝ => p.eval x) := by
    simpa using p.contDiff_aeval (𝕜 := ℝ) n
  exact hp.mul ((contDiff_const.add (contDiff_id.pow 2)).rpow_const_of_ne (fun x => by positivity))

/-- The literal differential operator in source equation (44). -/
@[expose] def cauchyDensityDifferentialOperator (s : ℝ) (N : ℕ) (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1+x^2)^3*iteratedDeriv 3 y x+8*x*(1+x^2)^2*iteratedDeriv 2 y x+
    2*(1+x^2)*(3+2*(N:ℝ)*((N:ℝ)+2*s)+(7-2*s^2)*x^2)*iteratedDeriv 1 y x+
      4*x*(1+s^2+2*(N:ℝ)*((N:ℝ)+2*s)+(1-s^2)*x^2)*y x

theorem cauchyDensityPolynomial_conjugation (s : ℝ) (N : ℕ) (p : ℝ[X]) :
    let A := s+(N:ℝ)
    cauchyWeightedDerivativePolynomial A p 3+
      C 8*X*cauchyWeightedDerivativePolynomial A p 2+
      2*(C (3+2*(N:ℝ)*((N:ℝ)+2*s))+C (7-2*s^2)*X^2)*cauchyWeightedDerivativePolynomial A p 1+
      4*X*(C (1+s^2+2*(N:ℝ)*((N:ℝ)+2*s))+C (1-s^2)*X^2)*p=
        (1+X^2)*pseudoJacobiKernelDifferentialOperator s N p := by
  simp only [cauchyWeightedDerivativePolynomial,pseudoJacobiShift,pseudoJacobiKernelDifferentialOperator,
    derivative_mul,derivative_C,derivative_one,derivative_X,derivative_pow,
    map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,Nat.cast_ofNat,Nat.cast_zero,add_zero]
  simp
  norm_num only [C_ofNat]
  ring

theorem cauchyDensityDifferentialOperator_conjugation (s : ℝ) (N : ℕ) (p : ℝ[X]) (x : ℝ) :
    cauchyDensityDifferentialOperator s N (fun t : ℝ => p.eval t*cauchyWeight (s+(N:ℝ)) t) x=
      (1+x^2)*cauchyWeight (s+(N:ℝ)) x*(pseudoJacobiKernelDifferentialOperator s N p).eval x := by
  have h1 := iteratedDeriv_cauchyPolynomial_scaled (s+(N:ℝ)) p 1 x
  have h2 := iteratedDeriv_cauchyPolynomial_scaled (s+(N:ℝ)) p 2 x
  have h3 := iteratedDeriv_cauchyPolynomial_scaled (s+(N:ℝ)) p 3 x
  have hp := congrArg (fun q : ℝ[X] => q.eval x) (cauchyDensityPolynomial_conjugation s N p)
  simp only [eval_add,eval_mul,eval_C,eval_X,eval_pow,eval_ofNat,eval_one] at hp
  unfold cauchyDensityDifferentialOperator
  simp only [pow_one] at h1
  linear_combination h3+8*x*h2+2*(3+2*(N:ℝ)*((N:ℝ)+2*s)+(7-2*s^2)*x^2)*h1+
    cauchyWeight (s+(N:ℝ)) x*hp

end CauchyMoments
end
