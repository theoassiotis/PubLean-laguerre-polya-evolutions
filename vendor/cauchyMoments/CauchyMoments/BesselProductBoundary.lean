module
public import CauchyMoments.BesselMellinIntegrability
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Vanishing endpoint terms for actual weighted positive-real Bessel products. -/

public section
noncomputable section
open Set Filter Topology
namespace CauchyMoments

/-- The near-zero power estimate gives a zero right limit whenever the
combined exponent is strictly positive. No sign assumption on the orders is needed here. -/
theorem tendsto_weighted_besselProduct_zero (a b p : ℝ) (hp : 0<p+a+b) :
    Tendsto (fun x : ℝ => x^p*realBesselJ a x*realBesselJ b x) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨A,hA,ha⟩ := exists_realBesselJ_bound_zero a
  obtain ⟨B,hB,hb⟩ := exists_realBesselJ_bound_zero b
  have ht : Tendsto (fun x : ℝ => A*B*x^(p+a+b)) (𝓝[>] 0) (𝓝 0) := by
    have hr := (Real.continuousAt_rpow_const 0 (p+a+b) (Or.inr hp.le)).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0)
    simpa only [Real.zero_rpow hp.ne',mul_zero] using hr.const_mul (A*B)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ ht
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with x hx hx1
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hx p)]
  calc
    _ = x^p*(|realBesselJ a x| * |realBesselJ b x|) := by ring
    _ ≤ x^p*((A*x^a)*(B*x^b)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (ha x hx hx1.le) (hb x hx hx1.le)
        (abs_nonneg _) (mul_nonneg hA.le (Real.rpow_nonneg hx.le a))) (Real.rpow_nonneg hx.le p)
    _ = _ := by rw [Real.rpow_add hx (p+a) b,Real.rpow_add hx p a]; ring

/-- Positive-order Bessel decay makes every weighted product with p<1
vanish at infinity. -/
theorem tendsto_weighted_besselProduct_atTop (a b p : ℝ) (ha : 0<a) (hb : 0<b) (hp : p<1) :
    Tendsto (fun x : ℝ => x^p*realBesselJ a x*realBesselJ b x) atTop (𝓝 0) := by
  obtain ⟨Ra,A,hRa,hA,hba⟩ := exists_realBesselJ_bound_infty a ha
  obtain ⟨Rb,B,hRb,_,hbb⟩ := exists_realBesselJ_bound_infty b hb
  have ht : Tendsto (fun x : ℝ => A*B*x^(p-1)) atTop (𝓝 0) := by
    have hr := tendsto_rpow_neg_atTop (show 0<1-p by linarith)
    rw [show -(1-p)=p-1 by ring] at hr
    simpa only [mul_zero] using hr.const_mul (A*B)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ ht
  filter_upwards [eventually_ge_atTop Ra,eventually_ge_atTop Rb] with x hxa hxb
  have hx : 0<x := by linarith only [hRa,hxa]
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hx p)]
  calc
    _ = x^p*(|realBesselJ a x| * |realBesselJ b x|) := by ring
    _ ≤ x^p*((A*x^(-(1/2:ℝ)))*(B*x^(-(1/2:ℝ)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (hba x hxa) (hbb x hxb)
        (abs_nonneg _) (mul_nonneg hA (Real.rpow_nonneg hx.le _))) (Real.rpow_nonneg hx.le p)
    _ = _ := by
      rw [show p-1=p+(-(1/2:ℝ))+(-(1/2:ℝ)) by ring,
        Real.rpow_add hx,Real.rpow_add hx]
      ring

end CauchyMoments
end
