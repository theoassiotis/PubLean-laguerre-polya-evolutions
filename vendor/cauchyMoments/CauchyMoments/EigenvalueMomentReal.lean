/- Real-value and initial-value bridges for actual eigenvalue moments. -/
module
public import CauchyMoments.CauchyEigenvalueMoment
public import CauchyMoments.RealMoment
public import CauchyMoments.MomentInitialValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
public section
noncomputable section
open Polynomial MeasureTheory
namespace CauchyMoments

theorem cauchyEigenvalueMoment_ofReal (s : ℝ) (N : ℕ) (hs : 0<s)
    (k : ℝ) (hk : -1/2<k) (hsk : k<s-1/2) :
    cauchyEigenvalueMoment s N hs (k:ℂ) (by simpa using hk) (by simpa using hsk) =
      Complex.ofReal (pseudoJacobiRealKernelMomentIntegral s N hs k) := by
  rw [cauchyEigenvalueMoment_eq_kernel]
  simp_rw [pseudoJacobiKernelMomentIntegrand_ofReal]
  exact integral_complex_ofReal

theorem cauchyEigenvalueMoment_ofReal_normalized (s : ℝ) (N : ℕ) (hs : 0<s)
    (hN : 0<N) (k : ℝ) (hk : -1/2<k) (hsk : k<s-1/2) :
    cauchyEigenvalueMoment s N hs (k:ℂ) (by simpa using hk) (by simpa using hsk) /
      (Complex.Gamma ((k:ℂ)+1/2)*Complex.Gamma ((s:ℂ)-(k:ℂ)-1/2)) =
      Complex.ofReal ((pseudoJacobiRealMomentPolynomial s N hs).eval k) := by
  rw [normalized_cauchyEigenvalueMoment s N hs hN, pseudoJacobiRealMomentPolynomial_eval_map]

theorem cauchyEigenvalueMoment_zero (s : ℝ) (N : ℕ) (hs : 0<s) (hhalf : 1/2<s) :
    cauchyEigenvalueMoment s N hs 0 (by norm_num) (by norm_num; linarith) =
      Complex.ofReal (2*s*(N:ℝ)*(2*s+(N:ℝ))/((2*s-1)*(2*s+1))) := by
  have h := cauchyEigenvalueMoment_ofReal s N hs 0 (by norm_num) (by linarith)
  simp only [Complex.ofReal_zero] at h
  rw [h]
  apply congrArg Complex.ofReal
  unfold pseudoJacobiRealKernelMomentIntegral
  simp only [mul_zero, Real.rpow_zero, one_mul]
  exact integral_one_add_sq_pseudoJacobiKernelDensity s N hs hhalf

end CauchyMoments
end
