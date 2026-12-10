module
public import CauchyMoments.BesselProductIntegrability
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Absolute convergence of the actual single-Bessel Mellin integral on its positive-order strip. -/

public section
noncomputable section
open MeasureTheory Set
namespace CauchyMoments

theorem exists_realBesselJ_bound_infty (a : ℝ) (ha : 0<a) :
    ∃ R C : ℝ,1≤R ∧ 0≤C ∧ ∀ x : ℝ,R≤x → |realBesselJ a x|≤C*x^(-(1/2:ℝ)) := by
  obtain ⟨R,C,hR,hC,hbound⟩ := exists_realBesselJ_sq_bound_infty a ha
  refine ⟨R,Real.sqrt C,hR,Real.sqrt_nonneg _,?_⟩
  intro x hx
  have hx0 : 0<x := by linarith
  have hs : |realBesselJ a x|^2≤C/x := by
    rw [sq_abs]
    apply (le_div_iff₀ hx0).mpr
    simpa only [mul_comm] using hbound x hx
  calc
    _ ≤ Real.sqrt (C/x) := Real.le_sqrt_of_sq_le hs
    _ = _ := by
      rw [Real.sqrt_div hC,Real.sqrt_eq_rpow x,Real.rpow_neg hx0.le]
      rfl

theorem integrableOn_besselMellin (a l : ℝ) (ha : 0<a) (hl : 1/2<l) (hla : l<a+1) :
    IntegrableOn (fun x : ℝ => x^(-l)*realBesselJ a x) (Ioi 0) := by
  let f : ℝ → ℝ := fun x => x^(-l)*realBesselJ a x
  have hc : ContinuousOn f (Ioi 0) :=
    (continuousOn_id.rpow_const (fun _ hx => Or.inl hx.ne')).mul (continuousOn_realBesselJ a)
  obtain ⟨C,hC,hbound⟩ := exists_realBesselJ_bound_zero a
  have hzero : IntegrableOn f (Ioo 0 1) := by
    have hi := ((intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0:ℝ)<1)).mpr
      (show -1< -l+a by linarith)).const_mul C
    apply hi.mono' ((hc.mono (fun _ hx => hx.1)).aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
    change ‖x^(-l)*realBesselJ a x‖≤C*x^(-l+a)
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hx.1 _),Real.rpow_add hx.1]
    calc
      _ ≤ x^(-l)*(C*x^a) := mul_le_mul_of_nonneg_left (hbound x hx.1 hx.2.le) (Real.rpow_nonneg hx.1.le _)
      _ = _ := by ring
  obtain ⟨R,D,hR,_,htail⟩ := exists_realBesselJ_bound_infty a ha
  have hinf : IntegrableOn f (Ioi R) := by
    have hi := (integrableOn_Ioi_rpow_of_lt (show -l-1/2< -1 by linarith)
      (show 0<R by linarith)).const_mul D
    apply hi.mono' ((hc.mono (fun x hx => lt_trans (show 0<R by linarith) hx)).aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    have hx0 : 0<x := lt_trans (show 0<R by linarith) hx
    change ‖x^(-l)*realBesselJ a x‖≤D*x^(-l-1/2)
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hx0 _),
      show -l-1/2=(-l)+(-(1/2:ℝ)) by ring,Real.rpow_add hx0]
    calc
      _ ≤ x^(-l)*(D*x^(-(1/2:ℝ))) :=
        mul_le_mul_of_nonneg_left (htail x hx.le) (Real.rpow_nonneg hx0.le _)
      _ = _ := by ring
  have hmid : IntegrableOn f (Icc 1 R) :=
    (hc.mono (fun x hx => show 0<x by linarith [hx.1])).integrableOn_Icc
  apply ((hzero.union hmid).union hinf).mono_set
  intro x hx
  by_cases hx1 : x<1
  · exact Or.inl (Or.inl ⟨hx,hx1⟩)
  · by_cases hxR : x≤R
    · exact Or.inl (Or.inr ⟨le_of_not_gt hx1,hxR⟩)
    · exact Or.inr (lt_of_not_ge hxR)

end CauchyMoments
end
