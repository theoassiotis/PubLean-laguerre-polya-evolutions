/- Consequences of the all-positive Hahn polynomial identity. -/
module
public import CauchyMoments.AllParameterHahn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Optimal second initial moment and entire polynomial reflection

The global positive-parameter polynomial equation can be evaluated at zero
without evaluating a raw moment at a negative argument. Gamma normalization
is used only at `k = 0` and `k = 1`, where it is valid when `s > 3/2`.
This gives the source second initial moment on its full convergence range.

Complexification of the real polynomial reflection gives an identity for
the entire normalized moment polynomial at every complex argument. This is
not a reflection assertion for raw ensemble moments outside their defining
convergence strip.
-/

public section
noncomputable section
open Polynomial MeasureTheory
namespace CauchyMoments

private theorem realMomentGammaFactor_zero_eq_one (s : ℝ) (hs : 3/2<s) :
    realMomentGammaFactor s 0=(2*s-3)*realMomentGammaFactor s 1 := by
  have ha : Real.Gamma (1+1/2)=(1/2)*Real.Gamma (1/2) := by
    rw [show (1:ℝ)+1/2=(1/2)+1 by ring]
    exact Real.Gamma_add_one (by norm_num)
  have hb : Real.Gamma (s-1/2)=(s-3/2)*Real.Gamma (s-3/2) := by
    rw [show s-1/2=(s-3/2)+1 by ring]
    exact Real.Gamma_add_one (by linarith)
  unfold realMomentGammaFactor
  rw [zero_add,sub_zero,ha,hb,show s-1-1/2=s-3/2 by ring]
  ring

theorem pseudoJacobiRealMomentPolynomial_one_relation_of_pos (s : ℝ) (N : ℕ)
    (hs : 0<s) (hN : 0<N) :
    (2*s+3)*(pseudoJacobiRealMomentPolynomial s N hs).eval 1 =
      ((N:ℝ)*((N:ℝ)+2*s)+2)*(pseudoJacobiRealMomentPolynomial s N hs).eval 0 := by
  have h := congrArg (fun p : ℝ[X] => p.eval 0)
    (differenceOperator_pseudoJacobiRealMomentPolynomial_eq_zero_of_pos s N hs hN)
  rw [differenceOperator_eval] at h
  norm_num at h
  nlinarith only [h]

theorem pseudoJacobiRealKernelMomentIntegral_one_of_gt_three_halves (s : ℝ) (N : ℕ)
    (hs : 0<s) (hthreehalves : 3/2<s) (hN : 0<N) :
    pseudoJacobiRealKernelMomentIntegral s N hs 1 =
      pseudoJacobiRealKernelMomentIntegral s N hs 0*
        ((N:ℝ)*((N:ℝ)+2*s)+2)/((2*s+3)*(2*s-3)) := by
  have h0 := normalized_real_pseudoJacobiKernelMoment s N hs hN 0 (by norm_num) (by linarith)
  have h1 := normalized_real_pseudoJacobiKernelMoment s N hs hN 1 (by norm_num) (by linarith)
  change pseudoJacobiRealKernelMomentIntegral s N hs 0/realMomentGammaFactor s 0=_ at h0
  change pseudoJacobiRealKernelMomentIntegral s N hs 1/realMomentGammaFactor s 1=_ at h1
  have hq := pseudoJacobiRealMomentPolynomial_one_relation_of_pos s N hs hN
  rw [←h0,←h1,realMomentGammaFactor_zero_eq_one s hthreehalves] at hq
  have hg := (realMomentGammaFactor_pos s 1 (by norm_num) (by linarith)).ne'
  have hm : 2*s-3≠0 := by linarith
  have hp : 2*s+3≠0 := by linarith
  field_simp at hq ⊢
  nlinarith only [hq]

theorem cauchyEigenvalueMoment_one_of_gt_three_halves (s : ℝ) (N : ℕ)
    (hs : 0<s) (hthreehalves : 3/2<s) (hN : 0<N) :
    cauchyEigenvalueMoment s N hs 1 (by norm_num) (by norm_num; linarith) =
      Complex.ofReal ((2*s*(N:ℝ)*(2*s+(N:ℝ))/((2*s-1)*(2*s+1)))*
        (2*(N:ℝ)*s+(N:ℝ)^2+2)/((2*s+3)*(2*s-3))) := by
  have h := cauchyEigenvalueMoment_ofReal s N hs 1 (by norm_num) (by linarith)
  simp only [Complex.ofReal_one] at h
  rw [h,pseudoJacobiRealKernelMomentIntegral_one_of_gt_three_halves s N hs hthreehalves hN]
  have h0 : pseudoJacobiRealKernelMomentIntegral s N hs 0 =
      2*s*(N:ℝ)*(2*s+(N:ℝ))/((2*s-1)*(2*s+1)) := by
    unfold pseudoJacobiRealKernelMomentIntegral
    simp only [mul_zero,Real.rpow_zero,one_mul]
    exact integral_one_add_sq_pseudoJacobiKernelDensity s N hs (by linarith)
  rw [h0]
  congr 1
  ring

theorem pseudoJacobiWholeLineMomentPolynomial_reflection_of_pos
    (s : ℝ) (N : ℕ) (hs : 0<s) (hN : 0<N) :
    (pseudoJacobiWholeLineMomentPolynomial s N hs).comp (-X-2) =
      C ((-1:ℂ)^(N-1))*pseudoJacobiWholeLineMomentPolynomial s N hs := by
  have h := congrArg (Polynomial.map Complex.ofRealHom)
    (pseudoJacobiRealMomentPolynomial_reflection_of_pos s N hs hN)
  simpa only [Polynomial.map_comp,Polynomial.map_sub,Polynomial.map_neg,
    Polynomial.map_X,Polynomial.map_ofNat,Polynomial.map_mul,Polynomial.map_C,
    pseudoJacobiRealMomentPolynomial_map,Complex.ofRealHom_eq_coe,
    Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_one] using h

theorem pseudoJacobiWholeLineMomentPolynomial_eval_reflection_of_pos
    (s : ℝ) (N : ℕ) (hs : 0<s) (hN : 0<N) (k : ℂ) :
    (pseudoJacobiWholeLineMomentPolynomial s N hs).eval (-k-2) =
      (-1:ℂ)^(N-1)*(pseudoJacobiWholeLineMomentPolynomial s N hs).eval k := by
  have h := congrArg (fun p : ℂ[X] => p.eval k)
    (pseudoJacobiWholeLineMomentPolynomial_reflection_of_pos s N hs hN)
  simpa only [eval_comp,eval_sub,eval_neg,eval_X,eval_ofNat,eval_mul,eval_C] using h

end CauchyMoments
end
