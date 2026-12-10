module
public import CauchyMoments.BesselZeroBound
public import CauchyMoments.BesselInfinityBound
public import CauchyMoments.QuadraticBeta
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Absolute convergence of actual positive-order Bessel products from proved endpoint bounds. -/

public section
noncomputable section
open MeasureTheory Set
namespace CauchyMoments

theorem continuousOn_realBesselJ (a : ℝ) : ContinuousOn (realBesselJ a) (Ioi 0) := by
  intro x hx
  exact (hasDerivAt_realBesselJ a x hx).continuousAt.continuousWithinAt

theorem integrableOn_besselProduct (a b l : ℝ) (ha : 0<a) (hb : 0<b)
    (hl : 0<l) (hlab : l<a+b+1) :
    IntegrableOn (fun t : ℝ => t^(-l)*realBesselJ a t*realBesselJ b t) (Ioi 0) := by
  let f : ℝ → ℝ := fun t => t^(-l)*realBesselJ a t*realBesselJ b t
  have hcont : ContinuousOn f (Ioi 0) :=
    ((continuousOn_id.rpow_const (fun _ ht => Or.inl ht.ne')).mul
      (continuousOn_realBesselJ a)).mul (continuousOn_realBesselJ b)
  obtain ⟨A,hA,hzeroA⟩ := exists_realBesselJ_bound_zero a
  obtain ⟨B,hB,hzeroB⟩ := exists_realBesselJ_bound_zero b
  have hzero : IntegrableOn f (Ioo 0 1) := by
    have hi := ((intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0:ℝ)<1)).mpr
      (show -1< -l+a+b by linarith)).const_mul (A*B)
    apply hi.mono' ((hcont.mono (fun _ ht => ht.1)).aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    have hpa := hzeroA t ht.1 ht.2.le
    have hpb := hzeroB t ht.1 ht.2.le
    change ‖t^(-l)*realBesselJ a t*realBesselJ b t‖≤A*B*t^(-l+a+b)
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (Real.rpow_pos_of_pos ht.1 (-l))]
    calc
      _ = t^(-l)*(|realBesselJ a t| * |realBesselJ b t|) := by ring
      _ ≤ t^(-l)*((A*t^a)*(B*t^b)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hpa hpb (abs_nonneg _) (mul_nonneg hA.le (Real.rpow_nonneg ht.1.le a)))
          (Real.rpow_nonneg ht.1.le (-l))
      _ = _ := by rw [Real.rpow_add ht.1 (-l+a) b,Real.rpow_add ht.1 (-l) a]; ring
  obtain ⟨Ra,Ca,hRa,hCa,hboundA⟩ := exists_realBesselJ_sq_bound_infty a ha
  obtain ⟨Rb,Cb,hRb,hCb,hboundB⟩ := exists_realBesselJ_sq_bound_infty b hb
  let R := max Ra Rb
  have hR : 1≤R := le_trans hRa (le_max_left _ _)
  have htailbound (t : ℝ) (ht : R≤t) :
      |realBesselJ a t*realBesselJ b t|≤((Ca+Cb)/2)/t := by
    have hta := hboundA t (le_trans (le_max_left _ _) ht)
    have htb := hboundB t (le_trans (le_max_right _ _) ht)
    have hab : |realBesselJ a t*realBesselJ b t|≤
        ((realBesselJ a t)^2+(realBesselJ b t)^2)/2 := by
      apply abs_le.mpr
      constructor <;> nlinarith only [sq_nonneg (realBesselJ a t-realBesselJ b t),
        sq_nonneg (realBesselJ a t+realBesselJ b t)]
    have hm := mul_le_mul_of_nonneg_left hab (show 0≤t by linarith)
    apply (le_div_iff₀ (show 0<t by linarith)).mpr
    nlinarith only [hta,htb,hm]
  have htail : IntegrableOn f (Ioi R) := by
    have hi := (integrableOn_Ioi_rpow_of_lt (show -l-1< -1 by linarith)
      (show 0<R by linarith)).const_mul ((Ca+Cb)/2)
    apply hi.mono' ((hcont.mono (fun t ht => lt_trans (show 0<R by linarith) ht)).aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have ht0 : 0<t := lt_trans (show 0<R by linarith) ht
    change ‖t^(-l)*realBesselJ a t*realBesselJ b t‖≤((Ca+Cb)/2)*t^(-l-1)
    rw [Real.norm_eq_abs,show t^(-l)*realBesselJ a t*realBesselJ b t=
      t^(-l)*(realBesselJ a t*realBesselJ b t) by ring,abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos ht0 (-l))]
    calc
      _ ≤ t^(-l)*(((Ca+Cb)/2)/t) :=
        mul_le_mul_of_nonneg_left (htailbound t ht.le) (by positivity)
      _ = _ := by rw [Real.rpow_sub ht0 (-l) 1,Real.rpow_one]; ring
  have hmiddle : IntegrableOn f (Icc 1 R) :=
    (hcont.mono (fun t ht => show 0<t by linarith [ht.1])).integrableOn_Icc
  apply ((hzero.union hmiddle).union htail).mono_set
  intro t ht
  by_cases ht1 : t<1
  · exact Or.inl (Or.inl ⟨ht,ht1⟩)
  · by_cases htR : t≤R
    · exact Or.inl (Or.inr ⟨le_of_not_gt ht1,htR⟩)
    · exact Or.inr (lt_of_not_ge htR)

end CauchyMoments
end
