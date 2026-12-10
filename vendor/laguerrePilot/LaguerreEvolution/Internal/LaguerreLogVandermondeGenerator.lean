module

public import LaguerreEvolution.Internal.JacobiVarianceCancellations
public import LaguerreEvolution.Internal.JacobiLogVandermondeSourceJets
public import LaguerreEvolution.Internal.LaguerreItoCoefficients
import Mathlib.Tactic

/-! Source Step 2 Laguerre noncollision calculation. The linear variance
has exact zero triple cancellation, so the actual log-Vandermonde Itô rate
is nonnegative throughout the nonnegative separated chamber for β≥1. -/

public section

open Set
open scoped BigOperators

namespace LaguerreGeneral.Internal

lemma laguerre_variance_triple_cycle (x y z : ℝ)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    x/((x-y)*(x-z))+y/((y-z)*(y-x))+z/((z-x)*(z-y))=0 := by
  field_simp [sub_ne_zero.mpr hxy,sub_ne_zero.mpr hxz,sub_ne_zero.mpr hyz,
    sub_ne_zero.mpr hxy.symm,sub_ne_zero.mpr hxz.symm,sub_ne_zero.mpr hyz.symm]
  ring

lemma laguerre_variance_cross_sum_zero (n : ℕ) (z : Fin n → ℝ) (hz : Function.Injective z) :
    (∑ i,z i*((∑ j,(1 : ℝ)/(z i-z j))^2-∑ j,((1 : ℝ)/(z i-z j))^2))=0 := by
  let r := fun i j : Fin n => (1 : ℝ)/(z i-z j)
  let R := fun i j k : Fin n => if j=k then 0 else z i*r i j*r i k
  let S := ∑ i,∑ j,∑ k,R i j k
  have hcyc (F : Fin n → Fin n → Fin n → ℝ) :
      (∑ i,∑ j,∑ k,F j k i)=∑ i,∑ j,∑ k,F i j k := by
    change (∑ i,∑ j,∑ k,F j k i)=∑ j,∑ k,∑ i,F j k i
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
  have hc1 : (∑ i,∑ j,∑ k,R j k i)=S := hcyc R
  have hc2 : (∑ i,∑ j,∑ k,R k i j)=S := (hcyc (fun i j k => R j k i)).trans hc1
  have hpoint (i j k : Fin n) : R i j k+R j k i+R k i j=0 := by
    by_cases hij : i=j
    · subst j; simp [R,r]
    by_cases hik : i=k
    · subst k; simp [R,r]
    by_cases hjk : j=k
    · subst k; simp [R,r]
    have hh := laguerre_variance_triple_cycle (z i) (z j) (z k)
      (hz.ne hij) (hz.ne hik) (hz.ne hjk)
    simpa only [R,r,ite_eq_right hjk,ite_eq_right (Ne.symm hik),ite_eq_right hij,
      div_eq_mul_inv,mul_inv_rev,mul_assoc,mul_left_comm,mul_comm,one_mul,mul_one] using hh
  have hsum : (∑ i,∑ j,∑ k,(R i j k+R j k i+R k i j))=0 := by simp only [hpoint,Finset.sum_const_zero]
  simp only [Finset.sum_add_distrib,hc1,hc2] at hsum
  have hS : S=0 := by linarith only [hsum]
  have he : S=∑ i,z i*((∑ j,(1 : ℝ)/(z i-z j))^2-∑ j,((1 : ℝ)/(z i-z j))^2) := by
    apply Finset.sum_congr rfl
    intro i _
    exact finite_off_diagonal_product_sum n (z i) (r i)
  exact he.symm.trans hS

lemma laguerre_logV_source_ito_rate (n : ℕ) (d θ δ : ℝ) (hδ : 0 < δ)
    (z : Fin n → ℝ) (hz : ∀ i,0 ≤ z i)
    (hgap : ∀ i j,i ≠ j → δ ≤ |z i-z j|) :
    (∑ i,vectorPartial (jacobiSmoothLogVandermonde n δ) i z * laguerreItoDrift n d θ z i)+
      (1/2 : ℝ)*(∑ i,vectorSecondPartial (jacobiSmoothLogVandermonde n δ) i i z * laguerreItoDiffusion (z i)^2)=
      (4*θ-2)*(∑ i,z i*(∑ j,((1 : ℝ)/(z i-z j))^2)) := by
  let g := fun i => ∑ j,(1 : ℝ)/(z i-z j)
  let H := fun i => ∑ j,((1 : ℝ)/(z i-z j))^2
  have hinj : Function.Injective z := by
    intro i j hij
    by_contra hne
    have hg := hgap i j hne
    rw [hij,sub_self,abs_zero] at hg
    exact (not_le_of_gt hδ) hg
  have herase (i : Fin n) : (∑ j ∈ Finset.univ.erase i,(1 : ℝ)/(z i-z j))=g i :=
    Finset.sum_erase _ (a:=i) (f:=fun j => (1 : ℝ)/(z i-z j)) (by simp)
  have herase2 (i : Fin n) : (∑ j ∈ Finset.univ.erase i,(1 : ℝ)/(z i-z j)^2)=H i := by
    dsimp only [H]
    simpa only [one_div_pow] using
      (Finset.sum_erase Finset.univ (a:=i) (f:=fun j => (1 : ℝ)/(z i-z j)^2) (by simp))
  have hp (i : Fin n) : vectorPartial (jacobiSmoothLogVandermonde n δ) i z=g i :=
    (jacobiSmoothLogVandermonde_source_jets n δ hδ z hgap i).1.trans (herase i)
  have hpp (i : Fin n) : vectorSecondPartial (jacobiSmoothLogVandermonde n δ) i i z= -H i :=
    (jacobiSmoothLogVandermonde_source_jets n δ hδ z hgap i).2.trans (congrArg Neg.neg (herase2 i))
  have hb (i : Fin n) : laguerreItoDrift n d θ z i=θ*d+4*θ*z i*g i := by
    have hs : (∑ j ∈ Finset.univ.erase i,2*z i/(z i-z j))=
        2*z i*(∑ j ∈ Finset.univ.erase i,(1 : ℝ)/(z i-z j)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [laguerreItoDrift,hs,herase]
    ring
  have hs (i : Fin n) : laguerreItoDiffusion (z i)^2=4*z i := laguerreItoDiffusion_sq _ (hz i)
  have hr (i : Fin n) : g i*(θ*d+4*θ*z i*g i)+(1/2 : ℝ)*(-H i*(4*z i))=
      (4*θ-2)*(z i*H i)+4*θ*(z i*((g i)^2-H i))+θ*d*g i := by ring
  have hzero : (∑ i,g i)=0 := reciprocal_gap_total_sum_zero n z
  have hcross : (∑ i,z i*((g i)^2-H i))=0 := laguerre_variance_cross_sum_zero n z hinj
  calc
    _ = ∑ i,(g i*(θ*d+4*θ*z i*g i)+(1/2 : ℝ)*(-H i*(4*z i))) := by
      simp only [hp,hpp,hb,hs,Finset.sum_add_distrib,Finset.mul_sum]
    _ = ∑ i,((4*θ-2)*(z i*H i)+4*θ*(z i*((g i)^2-H i))+θ*d*g i) :=
      Finset.sum_congr rfl fun i _ => hr i
    _ = _ := by
      simp only [Finset.sum_add_distrib,← Finset.mul_sum,hzero,hcross,mul_zero,add_zero]
      rfl

lemma laguerre_logV_source_ito_nonneg (n : ℕ) (d θ δ : ℝ)
    (hθ : (1/2 : ℝ) ≤ θ) (hδ : 0 < δ) (z : Fin n → ℝ) (hz : ∀ i,0 ≤ z i)
    (hgap : ∀ i j,i ≠ j → δ ≤ |z i-z j|) :
    0 ≤ (∑ i,vectorPartial (jacobiSmoothLogVandermonde n δ) i z * laguerreItoDrift n d θ z i)+
      (1/2 : ℝ)*(∑ i,vectorSecondPartial (jacobiSmoothLogVandermonde n δ) i i z * laguerreItoDiffusion (z i)^2) := by
  rw [laguerre_logV_source_ito_rate n d θ δ hδ z hz hgap]
  apply mul_nonneg (by linarith only [hθ])
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hz i) (Finset.sum_nonneg fun j _ => sq_nonneg _)

end LaguerreGeneral.Internal
