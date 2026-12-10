module
public import CauchyMoments.RealBessel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Contiguous regularized0F1 and actual adjacent Bessel recurrences. -/

public section
noncomputable section
open Complex FormalMultilinearSeries
namespace CauchyMoments

theorem regularized0F1_eq_tsum (a z : ℂ) :
    Complex.regularizedHGFun 0 {a} z=∑' n : ℕ,Complex.regularizedHGFunCoeff 0 {a} n*z^n := by
  unfold Complex.regularizedHGFun Complex.regularizedHGFunSeries FormalMultilinearSeries.sum
  apply tsum_congr
  intro n
  exact FormalMultilinearSeries.ofScalars_apply_eq _ _ _

theorem summable_regularized0F1 (a z : ℂ) :
    Summable (fun n : ℕ => Complex.regularizedHGFunCoeff 0 {a} n*z^n) := by
  have h := (Complex.regularizedHGFunSeries 0 {a}).summable (x := z) (by
    simp only [Complex.radius_regularizedHGFunSeries_zero_eq_top,Metric.mem_eball,edist_zero_right]
    exact ENNReal.coe_lt_top)
  simpa only [Complex.regularizedHGFunSeries,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul] using h

theorem regularized0F1_coeff_contiguous (a : ℂ) (ha : 0<a.re) (n : ℕ) :
    Complex.regularizedHGFunCoeff 0 {a} n=(a+(n:ℂ))*Complex.regularizedHGFunCoeff 0 {a+1} n := by
  have hz : a+(n:ℂ)≠0 := by
    intro he
    have hr := congrArg Complex.re he
    norm_num at hr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hg := Complex.Gamma_add_one (a+(n:ℂ)) hz
  have hgn : Complex.Gamma (a+(n:ℂ))≠0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num; positivity)
  have hn : (n.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
  simp only [Complex.regularizedHGFunCoeff,Multiset.map_zero,Multiset.prod_zero,
    Multiset.map_singleton,Multiset.prod_singleton]
  rw [show a+1+(n:ℂ)=(a+(n:ℂ))+1 by ring,hg]
  field_simp

theorem regularized0F1_contiguous (a z : ℂ) (ha : 0<a.re) :
    Complex.regularizedHGFun 0 {a} z=
      a*Complex.regularizedHGFun 0 {a+1} z+z*Complex.regularizedHGFun 0 {a+2} z := by
  have hs0 := summable_regularized0F1 a z
  have hs1 := summable_regularized0F1 (a+1) z
  have hs2 := summable_regularized0F1 (a+2) z
  have hst : Summable (fun n : ℕ => Complex.regularizedHGFunCoeff 0 {a+1} (n+1)*z^(n+1)) :=
    hs1.comp_injective (fun _ _ he => Nat.add_right_cancel he)
  rw [regularized0F1_eq_tsum,regularized0F1_eq_tsum,regularized0F1_eq_tsum,
    hs0.tsum_eq_zero_add,hs1.tsum_eq_zero_add,mul_add]
  rw [←tsum_mul_left,←tsum_mul_left,add_assoc,←(hst.mul_left a).tsum_add (hs2.mul_left z)]
  apply congrArg₂ (·+·)
  · simpa only [Nat.cast_zero,add_zero,pow_zero,mul_one] using regularized0F1_coeff_contiguous a ha 0
  · apply tsum_congr
    intro n
    have he := regularized0F1_coeff_contiguous a ha (n+1)
    have hd := regularized0F1_coeff_derivative (a+1) n
    rw [show (a+1)+1=a+2 by ring] at hd
    rw [he,pow_succ]
    push_cast at hd ⊢
    linear_combination (norm := ring_nf) z^n*z*hd

theorem besselJ_recurrence (a z : ℂ) (ha : 0<(a+1).re) (hz : z≠0) :
    Complex.besselJ a z=2*(a+1)/z*Complex.besselJ (a+1) z-Complex.besselJ (a+2) z := by
  have h := regularized0F1_contiguous (a+1) (-(z/2)^2) ha
  rw [show (a+1)+1=a+2 by ring,show (a+1)+2=(a+2)+1 by ring] at h
  unfold Complex.besselJ
  rw [h,Complex.cpow_add a 1 (div_ne_zero hz (by norm_num)),
    Complex.cpow_add a 2 (div_ne_zero hz (by norm_num)),Complex.cpow_one,Complex.cpow_two]
  field_simp [hz]
  ring_nf

theorem realBesselJ_recurrence (a x : ℝ) (ha : 0<a) (hx : 0<x) :
    realBesselJ a x=2*(a+1)/x*realBesselJ (a+1) x-realBesselJ (a+2) x := by
  apply Complex.ofReal_injective
  push_cast
  rw [realBesselJ_coe _ _ hx,realBesselJ_coe _ _ hx,realBesselJ_coe _ _ hx]
  push_cast
  exact besselJ_recurrence (a:ℂ) (x:ℂ) (by norm_num; linarith) (Complex.ofReal_ne_zero.mpr hx.ne')

theorem hasDerivAt_realBesselJ_succ (a x : ℝ) (ha : 0<a) (hx : 0<x) :
    HasDerivAt (realBesselJ (a+1)) (realBesselJ a x-(a+1)/x*realBesselJ (a+1) x) x := by
  have h := hasDerivAt_realBesselJ (a+1) x hx
  rw [show a+1+1=a+2 by ring] at h
  have hr := realBesselJ_recurrence a x ha hx
  convert! h using 1
  linear_combination (norm := ring_nf) hr

end CauchyMoments
end
