module
public import CauchyMoments.CauchyScaledMomentLimit
public import CauchyMoments.CauchyEigenvalueMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Actual absolute-power moments on the full positive exponent strip. -/
public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CauchyMoments

theorem continuous_abs_rpow (y : ℝ) (hy : 0≤y) : Continuous (fun x : ℝ => |x|^y) :=
  continuous_abs.rpow_const (fun _ => Or.inr hy)

theorem rpow_le_one_add_rpow (x y z : ℝ) (hx : 0≤x) (hy : 0≤y) (hyz : y≤z) :
    x^y≤1+x^z := by
  by_cases h : x≤1
  · exact (Real.rpow_le_one hx h hy).trans (le_add_of_nonneg_right (Real.rpow_nonneg hx z))
  · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) hyz).trans (by linarith)

theorem integrable_absMoment_gt_one (s y : ℝ) (N : ℕ) (hs : 1/2<s)
    (hy : 1<y) (hys : y<2*s+1) :
    Integrable (fun x : ℝ => |x|^y*pseudoJacobiKernelDensity s N (by linarith) x) := by
  have hi := integrable_pseudoJacobiRealKernelMomentIntegral_integrand s N (by linarith)
    ((y-2)/2) (by linarith) (by linarith)
  rw [show 2*((y-2)/2)=y-2 by ring] at hi
  apply hi.mono' (((continuous_abs_rpow y (by linarith)).mul
    (continuous_pseudoJacobiKernelDensity s N (by linarith))).aestronglyMeasurable)
  apply Eventually.of_forall
  intro x
  have hr := pseudoJacobiKernelDensity_nonneg s N (by linarith) x
  dsimp only [Pi.mul_apply,Pi.add_apply]
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity) hr)]
  by_cases hx : x=0
  · simp only [hx,abs_zero,Real.zero_rpow (by linarith : y≠0),zero_mul]
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (mul_nonneg (by positivity)
      (pseudoJacobiKernelDensity_nonneg _ _ _ _))
  · have he : |x|^y=|x|^(y-2)*x^2 := by
      rw [Real.rpow_sub (abs_pos.mpr hx),Real.rpow_two,sq_abs]
      field_simp
    rw [he]
    have hp : 0≤|x|^(y-2) := by positivity
    nlinarith

/-- Every positive source exponent below2s+1 has an actual integrable
finite-N absolute moment, including the range y≤1. -/
theorem integrable_absMoment (s y : ℝ) (N : ℕ) (hs : 1/2<s)
    (hy : 0<y) (hys : y<2*s+1) :
    Integrable (fun x : ℝ => |x|^y*pseudoJacobiKernelDensity s N (by linarith) x) := by
  let z := (max y 1+(2*s+1))/2
  have hz : 1<z := by dsimp [z];linarith [le_max_right y 1, max_lt hys (by linarith : (1:ℝ)<2*s+1)]
  have hyz : y<z := by dsimp [z];linarith [le_max_left y 1,max_lt hys (by linarith : (1:ℝ)<2*s+1)]
  have hzs : z<2*s+1 := by dsimp [z];linarith [max_lt hys (by linarith : (1:ℝ)<2*s+1)]
  have hi := (integrable_pseudoJacobiKernelDensity s N (by linarith)).add
    (integrable_absMoment_gt_one s z N hs hz hzs)
  apply hi.mono' (((continuous_abs_rpow y hy.le).mul
    (continuous_pseudoJacobiKernelDensity s N (by linarith))).aestronglyMeasurable)
  apply Eventually.of_forall
  intro x
  have hr := pseudoJacobiKernelDensity_nonneg s N (by linarith) x
  dsimp only [Pi.mul_apply,Pi.add_apply]
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity) hr)]
  have h := mul_le_mul_of_nonneg_right (rpow_le_one_add_rpow |x| y z (abs_nonneg _) hy.le hyz.le) hr
  simpa only [add_mul,one_mul] using h

theorem integrable_absPower_pair (s y : ℝ) (N : ℕ) (hs : 1/2<s)
    (hy : 0<y) (hys : y<2*s+1) (i j : Fin N) :
    Integrable (fun x : ℝ => |x|^y*((pseudoJacobiFinitePolynomial s N (by linarith) i).eval x*
      (pseudoJacobiFinitePolynomial s N (by linarith) j).eval x*cauchyWeight (s+(N:ℝ)) x)) := by
  have hg : AEStronglyMeasurable (fun x : ℝ => ((|x|^y:ℝ):ℂ)) :=
    (Complex.continuous_ofReal.comp (continuous_abs_rpow y hy.le)).aestronglyMeasurable
  have hgi : Integrable (fun x : ℝ => ((|x|^y*pseudoJacobiKernelDensity s N (by linarith) x:ℝ):ℂ)) :=
    (integrable_absMoment s y N hs hy hys).ofReal
  have hp := integrable_complex_pseudoJacobi_pair_of_kernel s N (by linarith)
    (fun x : ℝ => ((|x|^y:ℝ):ℂ)) hg (by simpa only [Complex.ofReal_mul] using hgi) i j
  simpa using hp.re

end CauchyMoments
end
