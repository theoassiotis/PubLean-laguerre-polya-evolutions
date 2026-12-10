/- Beta-prime change of variables for equation (34) of arXiv:2009.04752v2. -/
module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The complex beta-prime integral

The substitution u ↦ u/(1-u) transfers the compact beta integral to the
positive half-line. Integrability is transferred by the same Jacobian formula;
it is not an assumed input to the evaluation theorem. Positive real bases
justify the complex-power product and inverse identities without branch drift.
-/

public section
noncomputable section
open MeasureTheory Set
open scoped Real
namespace CauchyMoments

private theorem betaPrime_change_image :
    (fun x : ℝ => x / (1-x)) '' Ioo 0 1 = Ioi 0 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact div_pos hx.1 (sub_pos.mpr hx.2)
  · intro hy
    have hy' : 0 < y := hy
    have hd : 0 < 1+y := by linarith
    refine ⟨y/(1+y), ⟨div_pos hy' hd, (div_lt_one hd).mpr (by linarith)⟩, ?_⟩
    have hn : 1-y/(1+y) ≠ 0 := by
      have : y/(1+y) < 1 := (div_lt_one hd).mpr (by linarith)
      linarith
    field_simp
    ring

private theorem betaPrime_change_inj :
    InjOn (fun x : ℝ => x/(1-x)) (Ioo 0 1) := by
  intro x hx y hy h
  have hx' : 1-x ≠ 0 := ne_of_gt (sub_pos.mpr hx.2)
  have hy' : 1-y ≠ 0 := ne_of_gt (sub_pos.mpr hy.2)
  have hm := (div_eq_div_iff hx' hy').mp h
  nlinarith only [hm]

private theorem betaPrime_change_deriv (x : ℝ) (hx : x ∈ Ioo 0 1) :
    HasDerivWithinAt (fun x : ℝ => x/(1-x)) (1/(1-x)^2) (Ioo 0 1) x := by
  have hn : 1-x ≠ 0 := ne_of_gt (sub_pos.mpr hx.2)
  have h := (hasDerivAt_id x).div ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)) hn
  change HasDerivAt (fun t : ℝ => t/(1-t)) ((1*(1-x)-x*(0-1))/(1-x)^2) x at h
  have he : (1*(1-x)-x*(0-1))/(1-x)^2 = 1/(1-x)^2 := by ring
  rw [he] at h
  exact h.hasDerivWithinAt


private theorem betaPrime_change_integrand (a b : ℂ) (x : ℝ) (hx : x ∈ Ioo 0 1) :
    |1/(1-x)^2| •
      (((x/(1-x) : ℝ) : ℂ) ^ (a-1) *
        (1 + ((x/(1-x) : ℝ) : ℂ)) ^ (-a-b)) =
      (x : ℂ) ^ (a-1) * (1-(x:ℂ)) ^ (b-1) := by
  have hv : 0 < 1-x := sub_pos.mpr hx.2
  have hvC : ((1-x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
  have hbase : 1 + (x:ℂ) / ((1-x : ℝ) : ℂ) = (((1-x : ℝ) : ℂ))⁻¹ := by
    have hvc : 1-(x:ℂ) ≠ 0 := by exact_mod_cast hv.ne'
    push_cast
    field_simp [hvc]
    ring
  have hpow : ((((1-x : ℝ) : ℂ))⁻¹) ^ (-a-b) =
      (((1-x : ℝ) : ℂ)) ^ (a+b) := by
    rw [Complex.inv_cpow_ofReal_nonneg hv.le, ← Complex.cpow_neg]
    congr 1
    ring
  have hjac : ((1/(1-x)^2 : ℝ) : ℂ) = (((1-x : ℝ) : ℂ)) ^ (-2 : ℂ) := by
    push_cast
    simp only [Complex.cpow_neg, Complex.cpow_ofNat, one_div]
  rw [abs_of_pos (by positivity : 0 < 1/(1-x)^2), Complex.real_smul, hjac,
    Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hx.1.le hv.le, hbase, hpow]
  rw [div_eq_mul_inv, ← Complex.cpow_neg]
  have hsum : (-2 : ℂ) + (-(a-1)) + (a+b) = b-1 := by ring
  calc
    _ = (x:ℂ)^(a-1) *
        ((((1-x : ℝ) : ℂ))^(-2:ℂ) * (((1-x : ℝ) : ℂ))^(-(a-1)) *
          (((1-x : ℝ) : ℂ))^(a+b)) := by ring
    _ = (x:ℂ)^(a-1) * (((1-x : ℝ) : ℂ))^((-2:ℂ)+(-(a-1))+(a+b)) := by
      rw [← Complex.cpow_add _ _ hvC, ← Complex.cpow_add _ _ hvC]
    _ = (x:ℂ)^(a-1) * (1-(x:ℂ))^(b-1) := by
      rw [hsum, Complex.ofReal_sub, Complex.ofReal_one]

/-- The complex beta-prime integrand is integrable for parameters of positive real part. -/
theorem integrableOn_betaPrime (a b : ℂ) (ha : 0 < a.re) (hb : 0 < b.re) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (a-1) * (1+(x:ℂ)) ^ (-a-b)) (Ioi 0) := by
  have hchange := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    betaPrime_change_deriv betaPrime_change_inj
    (fun x : ℝ => (x : ℂ) ^ (a-1) * (1+(x:ℂ)) ^ (-a-b))
  rw [betaPrime_change_image] at hchange
  apply hchange.mpr
  have hbeta : IntegrableOn (fun x : ℝ =>
      (x:ℂ)^(a-1)*(1-(x:ℂ))^(b-1)) (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0:ℝ) ≤ 1)).mp
      (Complex.betaIntegral_convergent ha hb)
  exact hbeta.congr_fun (fun x hx => (betaPrime_change_integrand a b x hx).symm)
    measurableSet_Ioo

/-- The complex beta-prime integral equals the Gamma quotient. -/
theorem integral_betaPrime (a b : ℂ) (ha : 0 < a.re) (hb : 0 < b.re) :
    (∫ x : ℝ in Ioi 0, (x : ℂ) ^ (a-1) * (1+(x:ℂ)) ^ (-a-b)) =
      Complex.Gamma a * Complex.Gamma b / Complex.Gamma (a+b) := by
  calc
    _ = ∫ x : ℝ in Ioo 0 1, |1/(1-x)^2| •
        (((x/(1-x) : ℝ) : ℂ) ^ (a-1) *
          (1+((x/(1-x) : ℝ):ℂ)) ^ (-a-b)) := by
      rw [← betaPrime_change_image]
      exact integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
        betaPrime_change_deriv betaPrime_change_inj _
    _ = ∫ x : ℝ in Ioo 0 1, (x:ℂ)^(a-1)*(1-(x:ℂ))^(b-1) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      exact betaPrime_change_integrand a b
    _ = Complex.betaIntegral a b := by
      rw [Complex.betaIntegral, intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
        integral_Ioc_eq_integral_Ioo]
    _ = _ := Complex.betaIntegral_eq_Gamma_mul_div a b ha hb

end CauchyMoments
end
