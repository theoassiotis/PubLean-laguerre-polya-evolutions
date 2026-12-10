module
public import CauchyMoments.BesselGaussianSeries
public import CauchyMoments.BesselGaussianCoefficients
public import CauchyMoments.BesselBounded
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! The actual Gaussian-Bessel transform, proved by absolutely convergent termwise integration. -/

public section
noncomputable section
open MeasureTheory Set
namespace CauchyMoments

theorem integrableOn_gaussianBesselSeriesTerm (a b : ℝ) (n : ℕ) (ha : 0<a) (hb : 0<b) :
    IntegrableOn (gaussianBesselSeriesTerm a b n) (Ioi 0) := by
  exact (integrableOn_rpow_mul_exp_neg_mul_sq hb
    (show -1<2*a+2*(n:ℝ)+1 by have := Nat.cast_nonneg (α := ℝ) n; linarith)).const_mul _

theorem integral_gaussianBesselSeriesTerm (a b : ℝ) (n : ℕ) (ha : 0<a) (hb : 0<b) :
    (∫ x : ℝ in Ioi 0,gaussianBesselSeriesTerm a b n x)=
      (2*b)^(-(a+1))*((-1/(4*b))^n/(n.factorial:ℝ)) := by
  unfold gaussianBesselSeriesTerm
  rw [integral_const_mul,integral_gaussianBesselMonomial a b n ha hb,
    gaussianBessel_integrated_coefficient a b ((-1:ℝ)^n) n ha hb]
  rw [div_pow]

theorem integral_norm_gaussianBesselSeriesTerm (a b : ℝ) (n : ℕ) (ha : 0<a) (hb : 0<b) :
    (∫ x : ℝ in Ioi 0,‖gaussianBesselSeriesTerm a b n x‖)=
      (2*b)^(-(a+1))*((1/(4*b))^n/(n.factorial:ℝ)) := by
  have hD : 0<(2:ℝ)^a*4^n*(n.factorial:ℝ)*Real.Gamma (a+1+(n:ℝ)) := by
    apply mul_pos
    · positivity
    · apply Real.Gamma_pos_of_pos
      have := Nat.cast_nonneg (α := ℝ) n
      linarith
  have he : ∀ᵐ x : ℝ ∂volume.restrict (Ioi 0),‖gaussianBesselSeriesTerm a b n x‖=
      (1/((2:ℝ)^a*4^n*(n.factorial:ℝ)*Real.Gamma (a+1+(n:ℝ))))*
        (x^(2*a+2*(n:ℝ)+1)*Real.exp (-b*x^2)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    unfold gaussianBesselSeriesTerm
    rw [Real.norm_eq_abs,abs_mul,abs_div,abs_pow,abs_neg,abs_one,one_pow,
      abs_of_pos hD,abs_of_pos (mul_pos (Real.rpow_pos_of_pos hx _) (Real.exp_pos _))]
  rw [integral_congr_ae he,integral_const_mul,integral_gaussianBesselMonomial a b n ha hb,
    gaussianBessel_integrated_coefficient a b 1 n ha hb]
  rw [div_pow,one_pow]

theorem summable_integral_norm_gaussianBesselSeriesTerm (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    Summable (fun n : ℕ => ∫ x : ℝ in Ioi 0,‖gaussianBesselSeriesTerm a b n x‖) := by
  have h : HasSum (fun n : ℕ => (1/(4*b))^n/(n.factorial:ℝ)) (Real.exp (1/(4*b))) := by
    simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (1/(4*b):ℝ)
  simpa only [integral_norm_gaussianBesselSeriesTerm a b _ ha hb] using
    h.summable.mul_left ((2*b)^(-(a+1)))

theorem integrableOn_gaussianBessel (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    IntegrableOn (fun x : ℝ => x^(a+1)*Real.exp (-b*x^2)*realBesselJ a x) (Ioi 0) := by
  obtain ⟨C,_,hC⟩ := exists_realBesselJ_bound a ha
  have hc : ContinuousOn (fun x : ℝ => x^(a+1)*Real.exp (-b*x^2)*realBesselJ a x) (Ioi 0) :=
    ((continuousOn_id.rpow_const (fun _ hx => Or.inl hx.ne')).mul
      (show Continuous (fun x : ℝ => Real.exp (-b*x^2)) by fun_prop).continuousOn).mul
        (continuousOn_realBesselJ a)
  have hi := (integrableOn_rpow_mul_exp_neg_mul_sq hb (show -1<a+1 by linarith)).const_mul C
  apply hi.mono' (hc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  rw [Real.norm_eq_abs,abs_mul,abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hx (a+1)),abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ (x^(a+1)*Real.exp (-b*x^2))*C := mul_le_mul_of_nonneg_left (hC x hx) (mul_nonneg (Real.rpow_nonneg hx.le (a+1)) (Real.exp_pos _).le)
    _ = _ := by ring

/-- The Gaussian transform of the actual positive-order Bessel function.
Absolute termwise integration and all convergence inputs are proved internally. -/
theorem integral_gaussianBessel (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    (∫ x : ℝ in Ioi 0,x^(a+1)*Real.exp (-b*x^2)*realBesselJ a x)=
      (2*b)^(-(a+1))*Real.exp (-1/(4*b)) := by
  have hsum := hasSum_integral_of_summable_integral_norm
    (fun n => integrableOn_gaussianBesselSeriesTerm a b n ha hb)
    (summable_integral_norm_gaussianBesselSeriesTerm a b ha hb)
  have hexp : HasSum (fun n : ℕ => (-1/(4*b))^n/(n.factorial:ℝ)) (Real.exp (-1/(4*b))) := by
    simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (-1/(4*b):ℝ)
  have hknown := hexp.mul_left ((2*b)^(-(a+1)))
  simp_rw [integral_gaussianBesselSeriesTerm a b _ ha hb] at hsum
  calc
    _ = ∫ x : ℝ in Ioi 0,∑' n : ℕ,gaussianBesselSeriesTerm a b n x :=
      setIntegral_congr_fun measurableSet_Ioi (fun x hx => gaussianBessel_integrand_eq_tsum a b x hx)
    _ = _ := hsum.unique hknown

end CauchyMoments
end
