module
public import CauchyMoments.RealBessel
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A power bound for the actual real Bessel function near zero, from its literal entire factor. -/

public section
noncomputable section
open Set
namespace CauchyMoments

theorem continuous_regularized0F1 (a : ℂ) : Continuous (Complex.regularizedHGFun 0 {a}) := by
  exact continuous_iff_continuousAt.mpr (fun z => (Complex.analyticAt_regularizedHGFun_zero z).continuousAt)

theorem exists_realBesselJ_bound_zero (a : ℝ) :
    ∃ C : ℝ,0<C ∧ ∀ x : ℝ,0<x → x≤1 → |realBesselJ a x|≤C*x^a := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn
    (continuous_regularized0F1 ((a:ℂ)+1)).continuousOn
  refine ⟨max C 1/(2:ℝ)^a,div_pos (lt_of_lt_of_le zero_lt_one (le_max_right C 1))
    (Real.rpow_pos_of_pos (by norm_num) a),?_⟩
  intro x hx hx1
  have hm : -( (x:ℂ)/2)^2∈Metric.closedBall (0:ℂ) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,norm_neg,norm_pow,norm_div]
    norm_num [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx]
    rw [abs_of_pos (by positivity : (0:ℝ)<x/2)]
    linarith
  have hb := hC _ hm
  have hp : ((x:ℂ)/2)^(a:ℂ)=(((x/2)^a:ℝ):ℂ) := by
    rw [←Complex.ofReal_ofNat,←Complex.ofReal_div,Complex.ofReal_cpow (by positivity : (0:ℝ)≤x/2)]
  have hn : |realBesselJ a x|=(x/2)^a*‖Complex.regularizedHGFun 0 {(a:ℂ)+1} (-((x:ℂ)/2)^2)‖ := by
    rw [←Real.norm_eq_abs,←Complex.norm_real,realBesselJ_coe a x hx,Complex.besselJ,norm_mul,hp]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos (by positivity) a)]
  rw [hn,Real.div_rpow hx.le (by norm_num : (0:ℝ)≤2)]
  calc
    _ ≤ (x^a/(2:ℝ)^a)*max C 1 :=
      mul_le_mul_of_nonneg_left (hb.trans (le_max_left C 1)) (by positivity)
    _ = _ := by ring

end CauchyMoments
end
