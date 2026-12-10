module
public import CauchyMoments.BesselSonineTerms
public import CauchyMoments.BesselBounded
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The actual half-line Sonine square formula, with proved absolute convergence
and justified termwise integration. -/

public section
noncomputable section
open MeasureTheory Set
namespace CauchyMoments

theorem integrableOn_besselSonine (a x : ℝ) (ha : 0<a) (hx : 0<x) :
    IntegrableOn (fun t : ℝ => (1+t^2)^(-1:ℝ)*
      realBesselJ (2*a) (2*x*(1+t^2)^(-(1/2:ℝ)))) (Ioi 0) := by
  obtain ⟨C,_,hC⟩ := exists_realBesselJ_bound (2*a) (by linarith)
  have hw : Continuous (fun t : ℝ => (1+t^2)^(-1:ℝ)) :=
    (continuous_const.add (continuous_id.pow 2)).rpow_const (fun t => Or.inl (by positivity : (1:ℝ)+t^2≠0))
  have hq : Continuous (fun t : ℝ => 2*x*(1+t^2)^(-(1/2:ℝ))) :=
    continuous_const.mul ((continuous_const.add (continuous_id.pow 2)).rpow_const
      (fun t => Or.inl (by positivity : (1:ℝ)+t^2≠0)))
  have hc : ContinuousOn (fun t : ℝ => (1+t^2)^(-1:ℝ)*
      realBesselJ (2*a) (2*x*(1+t^2)^(-(1/2:ℝ)))) (Ioi 0) :=
    hw.continuousOn.mul ((continuousOn_realBesselJ (2*a)).comp hq.continuousOn
      (fun t _ => show 0<2*x*(1+t^2)^(-(1/2:ℝ)) by positivity))
  apply ((integrableOn_quadraticPower 1 (by norm_num)).const_mul C).mono'
    (hc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t _
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
  calc
    _ ≤ (1+t^2)^(-1:ℝ)*C := mul_le_mul_of_nonneg_left (hC _ (by positivity)) (by positivity)
    _ = _ := by ring

/-- Sonine's square formula for the actual Bessel function, in half-line
coordinates. The finite coefficient identity, absolute termwise integration,
and convergence of the actual integral are all proved. -/
theorem realBesselJ_sq_eq_sonine_integral (a x : ℝ) (ha : 0<a) (hx : 0<x) :
    (realBesselJ a x)^2=(2/Real.pi)*
      (∫ t : ℝ in Ioi 0,(1+t^2)^(-1:ℝ)*realBesselJ (2*a) (2*x*(1+t^2)^(-(1/2:ℝ)))) := by
  have hsum := integral_tsum_of_summable_integral_norm
    (fun n => integrableOn_sonineBesselSeriesTerm a x n ha)
    (summable_integral_norm_sonineBesselSeriesTerm a x ha)
  calc
    _ = ∑' n : ℕ,(2/Real.pi)*(∫ t : ℝ in Ioi 0,sonineBesselSeriesTerm a x n t) := by
      rw [realBesselJ_sq_eq_sonine_series a x ha hx]
      exact tsum_congr (fun n => (scaled_integral_sonineBesselSeriesTerm a x n ha).symm)
    _ = (2/Real.pi)*(∫ t : ℝ in Ioi 0,∑' n : ℕ,sonineBesselSeriesTerm a x n t) := by
      rw [tsum_mul_left,hsum]
    _ = _ := by
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioi (fun t _ => (sonineBessel_integrand_eq_tsum a x t hx).symm)

end CauchyMoments
end
