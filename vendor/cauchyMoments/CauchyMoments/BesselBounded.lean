module
public import CauchyMoments.BesselProductIntegrability
import Mathlib.Tactic.Linarith

/-! A global bound for each actual positive-order real Bessel J from the proved endpoint bounds. -/

public section
noncomputable section
open Set
namespace CauchyMoments

theorem exists_realBesselJ_bound (a : ℝ) (ha : 0<a) :
    ∃ C : ℝ,0<C ∧ ∀ x : ℝ,0<x → |realBesselJ a x|≤C := by
  obtain ⟨A,hA,hzero⟩ := exists_realBesselJ_bound_zero a
  obtain ⟨R,B,hR,hB,htail⟩ := exists_realBesselJ_sq_bound_infty a ha
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_realBesselJ a).mono (fun x hx => show 0<x by linarith [hx.1]) :
      ContinuousOn (realBesselJ a) (Icc 1 R))
  refine ⟨max A (max D (B+1)),lt_of_lt_of_le hA (le_max_left _ _),?_⟩
  intro x hx
  by_cases hx1 : x≤1
  · have hp : x^a≤1 := Real.rpow_le_one hx.le hx1 ha.le
    have hz := hzero x hx hx1
    exact (hz.trans (by nlinarith)).trans (le_max_left _ _)
  by_cases hxR : x≤R
  · have hd := hD x ⟨le_of_not_ge hx1,hxR⟩
    rw [Real.norm_eq_abs] at hd
    exact hd.trans (le_trans (le_max_left _ _) (le_max_right _ _))
  · have hb := htail x (le_of_not_ge hxR)
    have hsq : (realBesselJ a x)^2≤B :=
      (le_mul_of_one_le_left (sq_nonneg _) (le_of_not_ge hx1)).trans hb
    have hab : |realBesselJ a x|≤B+1 := by
      apply abs_le.mpr
      constructor <;> nlinarith only [hsq,hB,sq_nonneg B]
    exact hab.trans (le_trans (le_max_right _ _) (le_max_right _ _))

end CauchyMoments
end
