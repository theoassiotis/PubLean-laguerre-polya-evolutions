module

public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Actual quadratic-variance pair/triple cancellations and finite reciprocal-gap bounds. No stochastic or prescribed-generator premise. -/

public section

open Set
open scoped BigOperators

namespace LaguerreGeneral.Internal

lemma jacobi_variance_divided_difference (x y : ℝ) (hxy : x ≠ y) :
    (x*(1-x)-y*(1-y))/(x-y)=1-x-y := by
  field_simp [sub_ne_zero.mpr hxy]
  ring
lemma jacobi_variance_triple_cycle (x y z : ℝ) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    x*(1-x)/((x-y)*(x-z))+y*(1-y)/((y-z)*(y-x))+z*(1-z)/((z-x)*(z-y))= -1 := by
  field_simp [sub_ne_zero.mpr hxy,sub_ne_zero.mpr hxz,sub_ne_zero.mpr hyz,
    sub_ne_zero.mpr hxy.symm,sub_ne_zero.mpr hxz.symm,sub_ne_zero.mpr hyz.symm]
  ring
lemma finite_off_diagonal_product_sum (n : ℕ) (q : ℝ) (a : Fin n → ℝ) :
    (∑ j,∑ k,if j=k then 0 else q*a j*a k)=q*((∑ j,a j)^2-∑ j,a j^2) := by
  have hp (j k : Fin n) : (if j=k then 0 else q*a j*a k)=
      q*a j*a k-(if j=k then q*a j^2 else 0) := by
    by_cases h : j=k
    · subst k; simp only [ite_true]; ring
    · simp only [ite_eq_right h,sub_zero]
  have hd : (∑ j,∑ k,if j=k then q*a j^2 else 0)=∑ j,q*a j^2 := by simp
  have hm : (∑ j,∑ k,q*a j*a k)=q*(∑ j,a j)^2 := by
    rw [pow_two,Finset.sum_mul_sum]
    simp only [Finset.mul_sum,mul_assoc]
  have hq : (∑ j,q*a j^2)=q*(∑ j,a j^2) := (Finset.mul_sum _ _ _).symm
  calc
    _ = (∑ j,∑ k,q*a j*a k)-(∑ j,∑ k,if j=k then q*a j^2 else 0) := by
      simp only [hp,Finset.sum_sub_distrib]
    _ = q*(∑ j,a j)^2-q*(∑ j,a j^2) := by rw [hm,hd,hq]
    _ = _ := by ring
lemma reciprocal_gap_total_sum_zero (n : ℕ) (z : Fin n → ℝ) :
    (∑ i,∑ j,(1 : ℝ)/(z i-z j))=0 := by
  have hh : (∑ i,∑ j,(1 : ℝ)/(z i-z j))= -(∑ i,∑ j,(1 : ℝ)/(z i-z j)) := by
    calc
      _ = ∑ j,∑ i,(1 : ℝ)/(z i-z j) := Finset.sum_comm
      _ = ∑ j,∑ i,-((1 : ℝ)/(z j-z i)) := by
        apply Finset.sum_congr rfl
        intro j _hj
        apply Finset.sum_congr rfl
        intro i _hi
        rw [show z i-z j= -(z j-z i) by ring,div_neg]
      _ = _ := by simp only [Finset.sum_neg_distrib]
  linarith only [hh]
lemma reciprocal_gap_linear_weighted_sum_le (n : ℕ) (z : Fin n → ℝ) (hz : Function.Injective z) :
    (∑ i,∑ j,z i/(z i-z j)) ≤ (n : ℝ)^2 := by
  have hp (i j : Fin n) : z i/(z i-z j)+z j/(z j-z i) ≤ (1 : ℝ) := by
    by_cases hij : i=j
    · subst j; norm_num
    · have hh : z i/(z i-z j)+z j/(z j-z i)=1 := by
        rw [show z j-z i= -(z i-z j) by ring,div_neg,← sub_eq_add_neg,← sub_div,
          div_self (sub_ne_zero.mpr (hz.ne hij))]
      exact hh.le
  have hswap : (∑ i,∑ j,z j/(z j-z i))=∑ i,∑ j,z i/(z i-z j) := Finset.sum_comm
  have hh : (∑ i,∑ j,z i/(z i-z j))+(∑ i,∑ j,z j/(z j-z i)) ≤ (n : ℝ)^2 := by
    calc
      _ = ∑ i,∑ j,(z i/(z i-z j)+z j/(z j-z i)) := by simp only [Finset.sum_add_distrib]
      _ ≤ ∑ _i : Fin n,∑ _j : Fin n,(1 : ℝ) := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hp i j
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
  rw [hswap] at hh
  nlinarith only [hh,sq_nonneg (n : ℝ)]
lemma jacobi_variance_cross_sum_lower (n : ℕ) (z : Fin n → ℝ) (hz : Function.Injective z) :
    -(n : ℝ)^3 ≤ ∑ i,z i*(1-z i)*((∑ j,(1 : ℝ)/(z i-z j))^2-∑ j,((1 : ℝ)/(z i-z j))^2) := by
  let r := fun i j : Fin n => (1 : ℝ)/(z i-z j)
  let R := fun i j k : Fin n => if j=k then 0 else z i*(1-z i)*r i j*r i k
  let S := ∑ i,∑ j,∑ k,R i j k
  have hcyc (F : Fin n → Fin n → Fin n → ℝ) :
      (∑ i,∑ j,∑ k,F j k i)=∑ i,∑ j,∑ k,F i j k := by
    change (∑ i,∑ j,∑ k,F j k i)=∑ j,∑ k,∑ i,F j k i
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
  have hc1 : (∑ i,∑ j,∑ k,R j k i)=S := hcyc R
  have hc2 : (∑ i,∑ j,∑ k,R k i j)=S := (hcyc (fun i j k => R j k i)).trans hc1
  have hpoint (i j k : Fin n) : (-1 : ℝ) ≤ R i j k+R j k i+R k i j := by
    by_cases hij : i=j
    · subst j; simp [R,r]
    by_cases hik : i=k
    · subst k; simp [R,r]
    by_cases hjk : j=k
    · subst k; simp [R,r]
    have hh := jacobi_variance_triple_cycle (z i) (z j) (z k) (hz.ne hij) (hz.ne hik) (hz.ne hjk)
    have he : R i j k+R j k i+R k i j= -1 := by
      simpa only [R,r,ite_eq_right hjk,ite_eq_right (Ne.symm hik),ite_eq_right hij,
        div_eq_mul_inv,mul_inv_rev,mul_assoc,mul_left_comm,mul_comm,one_mul,mul_one] using hh
    exact he.ge
  have hsum := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun j _ => Finset.sum_le_sum (s:=Finset.univ) fun k _ => hpoint i j k
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hc1,hc2] at hsum
  have hl : -(n : ℝ)^3 ≤ S := by
    have hn : 0 ≤ (n : ℝ)^3 := by positivity
    change (n : ℝ)*((n : ℝ)*((n : ℝ)*(-1))) ≤ S+S+S at hsum
    nlinarith only [hsum,hn]
  have he : S=∑ i,z i*(1-z i)*((∑ j,(1 : ℝ)/(z i-z j))^2-∑ j,((1 : ℝ)/(z i-z j))^2) := by
    apply Finset.sum_congr rfl
    intro i _hi
    exact finite_off_diagonal_product_sum n (z i*(1-z i)) (r i)
  exact hl.trans_eq he
end LaguerreGeneral.Internal
