module
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Actual Laplace-Gamma and inverse-Gamma integrals, with convergence and reciprocal substitution. -/

public section
noncomputable section
open MeasureTheory Set
namespace CauchyMoments

theorem integrableOn_laplaceGamma (u c : ℝ) (hu : 0<u) (hc : 0<c) :
    IntegrableOn (fun t : ℝ => t^(u-1)*Real.exp (-c*t)) (Ioi 0) := by
  simpa only [Real.rpow_one] using
    integrableOn_rpow_mul_exp_neg_mul_rpow (show -1<u-1 by linarith) (by norm_num : (0:ℝ)<1) hc

theorem integral_laplaceGamma (u c : ℝ) (hu : 0<u) (hc : 0<c) :
    (∫ t : ℝ in Ioi 0,t^(u-1)*Real.exp (-c*t))=c^(-u)*Real.Gamma u := by
  simpa only [Real.rpow_one,sub_add_cancel,div_one,one_div_one,mul_one] using
    integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := u-1) (by norm_num) (by linarith) hc

theorem inverseGamma_substitution_integrand (v c t : ℝ) (ht : 0<t) :
    t^(-2:ℝ)*((t⁻¹)^(-v-1)*Real.exp (-c/t⁻¹))=t^(v-1)*Real.exp (-c*t) := by
  have hp : (t⁻¹)^(-v-1)=t^(v+1) := by
    rw [←Real.rpow_neg_eq_inv_rpow]
    congr 1
    ring
  rw [hp,div_inv_eq_mul,←mul_assoc,←Real.rpow_add ht]
  congr 2
  ring

theorem integrableOn_inverseGamma (v c : ℝ) (hv : 0<v) (hc : 0<c) :
    IntegrableOn (fun b : ℝ => b^(-v-1)*Real.exp (-c/b)) (Ioi 0) := by
  have he := integrableOn_Ioi_comp_rpow_iff (fun b : ℝ => b^(-v-1)*Real.exp (-c/b))
    (p := -1) (by norm_num)
  norm_num only [abs_neg,abs_one,one_mul,show (-1:ℝ)-1=-2 by norm_num,Real.rpow_neg_one,smul_eq_mul] at he
  apply he.mp
  apply (integrableOn_laplaceGamma v c hv hc).congr_fun _ measurableSet_Ioi
  intro t ht
  exact (inverseGamma_substitution_integrand v c t ht).symm

theorem integral_inverseGamma (v c : ℝ) (hv : 0<v) (hc : 0<c) :
    (∫ b : ℝ in Ioi 0,b^(-v-1)*Real.exp (-c/b))=c^(-v)*Real.Gamma v := by
  have he := integral_comp_rpow_Ioi (fun b : ℝ => b^(-v-1)*Real.exp (-c/b))
    (p := -1) (by norm_num)
  norm_num only [abs_neg,abs_one,one_mul,show (-1:ℝ)-1=-2 by norm_num,Real.rpow_neg_one,smul_eq_mul] at he
  rw [←he]
  calc
    _ = ∫ t : ℝ in Ioi 0,t^(v-1)*Real.exp (-c*t) :=
      setIntegral_congr_fun measurableSet_Ioi (fun t ht => inverseGamma_substitution_integrand v c t ht)
    _ = _ := integral_laplaceGamma v c hv hc

end CauchyMoments
end
