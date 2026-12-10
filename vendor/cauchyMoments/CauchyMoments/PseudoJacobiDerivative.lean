/- Weighted pseudo-Jacobi density differential identity. -/
module
public import CauchyMoments.PseudoJacobiKernel
public import CauchyMoments.PseudoJacobiOrthogonality
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
/-!
# Differential identity for the actual pseudo-Jacobi intensity

The polynomial Green identity and a real rpow derivative give the derivative
of the weighted Wronskian. The proved Christoffel--Darboux identity supplies
the concrete finite kernel, giving source equation (22) for N=n+1 and s>0.
-/

public section
noncomputable section
open Polynomial MeasureTheory
namespace CauchyMoments

theorem hasDerivAt_cauchyWeightedPolynomial (A : ℝ) (p : ℝ[X]) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (1+t^2)*(cauchyWeight A t*p.eval t))
      (cauchyWeight A x*((1+x^2)*p.derivative.eval x-2*(A-1)*x*p.eval x)) x := by
  have hx : 0 < 1+x^2 := by positivity
  have hpow (t : ℝ) : (1+t^2)^(1-A) = (1+t^2)*(1+t^2)^(-A) := by
    rw [show 1-A=1+(-A) by ring, Real.rpow_add (by positivity : 0 < 1+t^2), Real.rpow_one]
  have hbase : HasDerivAt (fun t : ℝ => 1+t^2) (2*x) x := by
    have h2 : HasDerivAt (fun t : ℝ => t^2) (2*x) x := by
      convert! (hasDerivAt_id x).pow 2 using 1
      simp
    exact h2.const_add 1
  have hw := (hbase.rpow_const (p := 1-A) (Or.inl (ne_of_gt hx))).mul (p.hasDerivAt x)
  have heq : (fun t : ℝ => (1+t^2)*(cauchyWeight A t*p.eval t)) =
      (fun t : ℝ => (1+t^2)^(1-A)*p.eval t) := by
    funext t
    rw [hpow, cauchyWeight]
    ring
  rw [heq]
  convert hw using 1
  rw [show 1-A-1 = -A by ring, hpow]
  unfold cauchyWeight
  ring

theorem diagonalWronskian_stein (A : ℝ) (p q : ℝ[X]) :
    (1+X^2)*(diagonalWronskian p q).derivative-
      2*C (A-1)*X*diagonalWronskian p q =
      p*pseudoJacobiOperator A q-pseudoJacobiOperator A p*q := by
  simpa only [diagonalWronskian, mul_comm q p.derivative] using pseudoJacobi_green_identity A p q

theorem pseudoJacobiWronskian_stein (A : ℝ) (n : ℕ)
    (hn : (n:ℝ)<A) (hn1 : ((n+1:ℕ):ℝ)<A) :
    let p := pseudoJacobiPolynomial A n hn
    let q := pseudoJacobiPolynomial A (n+1) hn1
    (1+X^2)*(diagonalWronskian p q).derivative-
      2*C (A-1)*X*diagonalWronskian p q =
      C (2*((n:ℝ)+1-A))*p*q := by
  dsimp only
  rw [diagonalWronskian_stein, pseudoJacobiPolynomial_eigen,
    pseudoJacobiPolynomial_eigen]
  push_cast
  simp only [map_mul, map_add, map_sub, map_ofNat, map_natCast, map_one]
  ring

theorem hasDerivAt_pseudoJacobiWronskian (A : ℝ) (n : ℕ)
    (hn : (n:ℝ)<A) (hn1 : ((n+1:ℕ):ℝ)<A) (x : ℝ) :
    let p := pseudoJacobiPolynomial A n hn
    let q := pseudoJacobiPolynomial A (n+1) hn1
    HasDerivAt (fun t : ℝ => (1+t^2)*(cauchyWeight A t*(diagonalWronskian p q).eval t))
      (2*((n:ℝ)+1-A)*cauchyWeight A x*p.eval x*q.eval x) x := by
  dsimp only
  have h := hasDerivAt_cauchyWeightedPolynomial A
    (diagonalWronskian (pseudoJacobiPolynomial A n hn)
      (pseudoJacobiPolynomial A (n+1) hn1)) x
  have he := congrArg (fun p : ℝ[X] => p.eval x) (pseudoJacobiWronskian_stein A n hn hn1)
  simp only [eval_sub, eval_mul, eval_add, eval_one, eval_pow, eval_X, eval_ofNat, eval_C] at he
  rw [he] at h
  convert h using 1
  ring

theorem hasDerivAt_pseudoJacobiKernelDensity (s : ℝ) (n : ℕ) (hs : 0<s) (x : ℝ) :
    let A := s+((n+1:ℕ):ℝ)
    let p := pseudoJacobiPolynomial A n (by dsimp [A]; push_cast; linarith)
    let q := pseudoJacobiPolynomial A (n+1) (by dsimp [A]; linarith)
    let h := pseudoJacobiNorm A n (by dsimp [A]; push_cast; linarith)
    HasDerivAt (fun t : ℝ => (1+t^2)*pseudoJacobiKernelDensity s (n+1) hs t)
      (-2*s*cauchyWeight A x*p.eval x*q.eval x/h) x := by
  let A := s+((n+1:ℕ):ℝ)
  have hn : (n:ℝ)<A := by dsimp [A]; push_cast; linarith
  have hn1 : ((n+1:ℕ):ℝ)<A := by dsimp [A]; linarith
  have hnL2 : (n:ℝ)<A-1/2 := by dsimp [A]; push_cast; linarith
  let p := pseudoJacobiPolynomial A n hn
  let q := pseudoJacobiPolynomial A (n+1) hn1
  let h := pseudoJacobiNorm A n hnL2
  change HasDerivAt _ (-2*s*cauchyWeight A x*p.eval x*q.eval x/h) x
  have hCD : pseudoJacobiKernelPolynomial s (n+1) hs = C (h⁻¹)*diagonalWronskian p q :=
    pseudoJacobiKernelPolynomial_christoffelDarboux s n hs
  have heq : (fun t : ℝ => (1+t^2)*pseudoJacobiKernelDensity s (n+1) hs t) =
      (fun t : ℝ => h⁻¹*((1+t^2)*(cauchyWeight A t*(diagonalWronskian p q).eval t))) := by
    funext t
    unfold pseudoJacobiKernelDensity
    rw [hCD, eval_mul, eval_C]
    ring
  rw [heq]
  have hd := (hasDerivAt_pseudoJacobiWronskian A n hn hn1 x).const_mul h⁻¹
  convert hd using 1
  change -2*s*cauchyWeight A x*p.eval x*q.eval x/h =
    h⁻¹*(2*((n:ℝ)+1-A)*cauchyWeight A x*p.eval x*q.eval x)
  have hscl : 2*((n:ℝ)+1-A) = -2*s := by dsimp [A]; push_cast; ring
  rw [hscl]
  ring

end CauchyMoments
end
