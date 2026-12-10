module
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Actual derivatives of Mathlib's regularized 0F1 and Bessel J, obtained from their literal series. -/

public section
noncomputable section
open Complex FormalMultilinearSeries
namespace CauchyMoments

theorem regularized0F1_coeff_derivative (a : ℂ) (n : ℕ) :
    ((n+1:ℕ):ℂ)*Complex.regularizedHGFunCoeff 0 {a} (n+1)=
      Complex.regularizedHGFunCoeff 0 {a+1} n := by
  simp only [Complex.regularizedHGFunCoeff,Multiset.map_zero,Multiset.prod_zero,
    Multiset.map_singleton,Multiset.prod_singleton,Nat.factorial_succ,Nat.cast_mul]
  have hn : ((n+1:ℕ):ℂ)≠0 := by exact_mod_cast Nat.succ_ne_zero n
  have he : a+((n+1:ℕ):ℂ)=(a+1)+(n:ℂ) := by push_cast; ring
  rw [he]
  rw [mul_assoc,←mul_div_assoc,mul_div_mul_left _ _ hn]

theorem hasDerivAt_regularized0F1 (a z : ℂ) :
    HasDerivAt (Complex.regularizedHGFun 0 {a}) (Complex.regularizedHGFun 0 {a+1} z) z := by
  let p := Complex.regularizedHGFunSeries 0 {a}
  have hr : p.radius=⊤ := Complex.radius_regularizedHGFunSeries_zero_eq_top
  have hd := p.hasFDerivAt_sum (x := z) (by rw [hr]; exact ENNReal.coe_lt_top)
  have hs := p.derivSeries.summable (x := z) (by
    apply Metric.mem_eball.mpr
    rw [edist_zero_right]
    exact lt_of_lt_of_le (by rw [hr]; exact ENNReal.coe_lt_top) p.radius_le_radius_derivSeries)
  have he : (p.derivSeries.sum z) 1=Complex.regularizedHGFun 0 {a+1} z := by
    have hm : (p.derivSeries.sum z) 1=∑' n,((p.derivSeries n) (fun _ => z)) 1 :=
      ((ContinuousLinearMap.apply ℂ ℂ) (1:ℂ)).map_tsum hs
    rw [hm]
    unfold Complex.regularizedHGFun Complex.regularizedHGFunSeries
    rw [FormalMultilinearSeries.sum]
    apply tsum_congr
    intro n
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff,
      FormalMultilinearSeries.apply_eq_pow_smul_coeff]
    simp only [_root_.smul_apply,smul_eq_mul,FormalMultilinearSeries.derivSeries_coeff_one,
      nsmul_eq_mul,FormalMultilinearSeries.coeff_ofScalars]
    dsimp only [p]
    rw [Complex.regularizedHGFunSeries_coeff]
    simpa only [Nat.cast_add,Nat.cast_one] using
      congrArg (fun v : ℂ => z^n*v) (regularized0F1_coeff_derivative a n)
  rw [←he]
  exact hd.hasDerivAt

theorem hasDerivAt_besselJ (a z : ℂ) (hz : z∈Complex.slitPlane) :
    HasDerivAt (Complex.besselJ a) (a/z*Complex.besselJ a z-Complex.besselJ (a+1) z) z := by
  have hz0 : z≠0 := Complex.slitPlane_ne_zero hz
  have hz2 : z/2∈Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff] at hz ⊢
    norm_num [Complex.div_re,Complex.div_im]
    rcases hz with hr|hi
    · exact Or.inl (by linarith)
    · exact Or.inr hi
  have hbase := (hasDerivAt_id z).div_const (2:ℂ)
  have harg : HasDerivAt (fun w : ℂ => -(w/2)^2) (-z/2) z := by
    convert (hbase.pow 2).neg using 1
    · rfl
    · dsimp
      ring
  have h := (hbase.cpow_const (c := a) hz2).mul ((hasDerivAt_regularized0F1 (a+1) (-(z/2)^2)).comp z harg)
  have hp : z/2≠0 := div_ne_zero hz0 (by norm_num)
  have hval : a/z*Complex.besselJ a z-Complex.besselJ (a+1) z=
      (a*(z/2)^(a-1)*((1:ℂ)/2))*Complex.regularizedHGFun 0 {a+1} (-(z/2)^2)+
        (z/2)^a*(Complex.regularizedHGFun 0 {(a+1)+1} (-(z/2)^2)*(-z/2)) := by
    unfold Complex.besselJ
    rw [Complex.cpow_sub a 1 hp,Complex.cpow_add a 1 hp,Complex.cpow_one]
    field_simp
    ring
  rw [hval]
  exact h

end CauchyMoments
end
