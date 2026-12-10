module
public import CauchyMoments.CauchyScalingWeight
public import CauchyMoments.CauchyDensityScaleConstant
public import CauchyMoments.ScaledPolynomialWronskian
public import CauchyMoments.PseudoJacobiKernel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Exact finite Christoffel-Darboux assembly of the actual scaled Cauchy density. -/

public section
noncomputable section
open Polynomial
namespace CauchyMoments

@[expose] def cauchyScaledWronskian (s : ℝ) (N : ℕ) (hs : 0<s) (x : ℝ) : ℝ :=
  scaledPseudoJacobiRatio s N 1 hs x*scaledPseudoJacobiRatio (s+1) N 0 (by linarith) x+
    x*(scaledPseudoJacobiRatio (s+1) N 0 (by linarith) x*deriv (scaledPseudoJacobiRatio s N 1 hs) x-
      scaledPseudoJacobiRatio s N 1 hs x*deriv (scaledPseudoJacobiRatio (s+1) N 0 (by linarith)) x)

theorem cauchyScalingWeight_factor (s : ℝ) (N : ℕ) (x : ℝ) (hx : 0<x) :
    ((N+1:ℕ):ℝ)*((((N+1:ℕ):ℝ)*x)^(2*N))*cauchyWeight (s+((N+1:ℕ):ℝ)) (((N+1:ℕ):ℝ)*x)=
      ((N+1:ℕ):ℝ)^(-2*s-1)*x^(-2*s-2)*cauchyScalingWeight s N x := by
  let M : ℝ := ((N+1:ℕ):ℝ)
  have hM : 0<M := by dsimp [M]; positivity
  have hz : 0<M*x := mul_pos hM hx
  change M*(M*x)^(2*N)*(1+(M*x)^2)^(-(s+M))=M^(-2*s-1)*x^(-2*s-2)*(1+((M*x)^2)⁻¹)^(-s-M)
  have hb : 1+(M*x)^2=(M*x)^2*(1+((M*x)^2)⁻¹) := by field_simp; ring
  rw [hb,Real.mul_rpow (sq_nonneg _) (by positivity),←Real.rpow_two,←Real.rpow_mul hz.le,
    ←Real.rpow_natCast (M*x) (2*N)]
  have he : (M*x)^((2*N:ℕ):ℝ)*(M*x)^(2*-(s+M))=(M*x)^(-2*s-2) := by
    rw [←Real.rpow_add hz]
    congr 1
    dsimp [M]
    push_cast
    ring
  rw [←mul_assoc,show M*(M*x)^((2*N:ℕ):ℝ)*(M*x)^(2*-(s+M))=
    M*((M*x)^((2*N:ℕ):ℝ)*(M*x)^(2*-(s+M))) by ring,he,
    Real.mul_rpow hM.le hx.le,show -(s+M)= -s-M by ring]
  have hm : M*M^(-2*s-2)=M^(-2*s-1) := by
    nth_rw 1 [←Real.rpow_one M]
    rw [←Real.rpow_add hM]
    congr 1
    ring
  rw [←mul_assoc,hm]

theorem scaledCauchyDensity_eq_factors (s : ℝ) (N : ℕ) (hs : 0<s) (x : ℝ) (hx : 0<x) :
    ((N+1:ℕ):ℝ)*pseudoJacobiKernelDensity s (N+1) hs (((N+1:ℕ):ℝ)*x)=
      cauchyDensityScaleConstant s N hs*x^(-2*s-2)*cauchyScalingWeight s N x*cauchyScaledWronskian s N hs x := by
  let M : ℝ := ((N+1:ℕ):ℝ)
  let p := pseudoJacobiPolynomial (s+M) (N+1) (by dsimp [M]; linarith : ((N+1:ℕ):ℝ)<s+M)
  let q := pseudoJacobiPolynomial (s+M) N (by dsimp [M]; push_cast; linarith : (N:ℝ)<s+M)
  have hA : scaledPseudoJacobiRatio s N 1 hs=(fun t : ℝ => p.eval (M*t)/(M*t)^(N+1)) := rfl
  have hB : scaledPseudoJacobiRatio (s+1) N 0 (by linarith)=(fun t : ℝ => q.eval (M*t)/(M*t)^N) := by
    funext t
    unfold scaledPseudoJacobiRatio
    simp only [Nat.add_zero]
    have hpoly : pseudoJacobiPolynomial (s+1+(N:ℝ)) N (by linarith)=q := by
      dsimp only [q]
      congr 1
      dsimp [M]
      push_cast
      ring
    change (pseudoJacobiPolynomial (s+1+(N:ℝ)) N _).eval (M*t)/(M*t)^N=q.eval (M*t)/(M*t)^N
    rw [hpoly]
  have hW := polynomialWronskian_eq_scaled p q N M x (by dsimp [M]; positivity) hx
  rw [←hA,←hB,←congrFun hA x,←congrFun hB x] at hW
  change q.eval (M*x)*p.derivative.eval (M*x)-p.eval (M*x)*q.derivative.eval (M*x)=
    (M*x)^(2*N)*cauchyScaledWronskian s N hs x at hW
  rw [pseudoJacobiKernelDensity,pseudoJacobiKernelPolynomial_christoffelDarboux]
  simp only [eval_mul,eval_C,diagonalWronskian,eval_sub]
  change M*((pseudoJacobiNorm (s+M) N _)⁻¹*
    (q.eval (M*x)*p.derivative.eval (M*x)-p.eval (M*x)*q.derivative.eval (M*x))*cauchyWeight (s+M) (M*x))=_
  rw [hW]
  have hw := cauchyScalingWeight_factor s N x hx
  change M*(M*x)^(2*N)*cauchyWeight (s+M) (M*x)=M^(-2*s-1)*x^(-2*s-2)*cauchyScalingWeight s N x at hw
  unfold cauchyDensityScaleConstant
  change _=(M^(-2*s-1)/pseudoJacobiNorm (s+M) N _)*x^(-2*s-2)*cauchyScalingWeight s N x*cauchyScaledWronskian s N hs x
  calc
    _ = (M*(M*x)^(2*N)*cauchyWeight (s+M) (M*x))*(pseudoJacobiNorm (s+M) N _)⁻¹*cauchyScaledWronskian s N hs x := by ring
    _ = _ := by rw [hw]; ring

end CauchyMoments
end
