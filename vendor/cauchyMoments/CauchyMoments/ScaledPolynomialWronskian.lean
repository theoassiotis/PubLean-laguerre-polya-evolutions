module
public import CauchyMoments.JacobiBesselAsymptotic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Exact differentiation and Wronskian algebra for normalized actual polynomial evaluations. -/

public section
noncomputable section
open Polynomial Filter Topology
namespace CauchyMoments

theorem deriv_normalizedPolynomial (p : ℝ[X]) (n : ℕ) (M x : ℝ) (hM : 0<M) (hx : 0<x) :
    deriv (fun t : ℝ => p.eval (M*t)/(M*t)^n) x=
      M*p.derivative.eval (M*x)/(M*x)^n-(n:ℝ)/x*(p.eval (M*x)/(M*x)^n) := by
  have hz : 0<M*x := mul_pos hM hx
  have hid := (hasDerivAt_id x).const_mul M
  have hd := ((p.hasDerivAt (M*x)).comp x hid).mul
    (hid.rpow_const (p := -(n:ℝ)) (Or.inl hz.ne'))
  have he : (fun t : ℝ => p.eval (M*t)/(M*t)^n)=ᶠ[𝓝 x]
      (fun t : ℝ => p.eval (M*t)*(M*t)^(-(n:ℝ))) := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    rw [Real.rpow_neg (mul_pos hM ht).le,Real.rpow_natCast,div_eq_mul_inv]
  rw [(hd.congr_of_eventuallyEq he).deriv]
  dsimp only [Function.comp_apply,id_eq,mul_one]
  rw [Real.rpow_sub hz,Real.rpow_one,Real.rpow_neg hz.le,Real.rpow_natCast]
  field_simp
  ring

/-- The degree-difference-one polynomial Wronskian, expressed using actual
normalized evaluations and their actual real derivatives. -/
theorem polynomialWronskian_eq_scaled (p q : ℝ[X]) (N : ℕ) (M x : ℝ) (hM : 0<M) (hx : 0<x) :
    q.eval (M*x)*p.derivative.eval (M*x)-p.eval (M*x)*q.derivative.eval (M*x)=
      (M*x)^(2*N)*((p.eval (M*x)/(M*x)^(N+1))*(q.eval (M*x)/(M*x)^N)+
        x*((q.eval (M*x)/(M*x)^N)*deriv (fun t : ℝ => p.eval (M*t)/(M*t)^(N+1)) x-
          (p.eval (M*x)/(M*x)^(N+1))*deriv (fun t : ℝ => q.eval (M*t)/(M*t)^N) x)) := by
  rw [deriv_normalizedPolynomial p (N+1) M x hM hx,deriv_normalizedPolynomial q N M x hM hx]
  rw [pow_succ,show (M*x)^(2*N)=((M*x)^N)^2 by rw [←pow_mul]; congr 1; omega]
  push_cast
  have hz : M*x≠0 := (mul_pos hM hx).ne'
  field_simp
  ring

end CauchyMoments
end
