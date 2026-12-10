module

public import LaguerreEvolution.Internal.JacobiVarianceCancellations
public import LaguerreEvolution.Internal.JacobiC2ItoDrift
public import LaguerreEvolution.Internal.JacobiLogVandermondeSourceJets
import Mathlib.Tactic

/-! Actual log-Vandermonde Itô-rate expansion and source-generator lower bound, including the critical β=1 coefficient. No supplied jets or generator bound. -/

public section

open Set
open scoped BigOperators

namespace LaguerreGeneral.Internal

lemma jacobiSmoothLogVandermonde_source_ito_rate (n : ℕ) (a b θ δ : ℝ)
    (hδ : 0 < δ) (z : Fin n → ℝ) (hz : z ∈ Icc (0 : Fin n → ℝ) 1)
    (hgap : ∀ i j,i ≠ j → δ ≤ |z i-z j|) :
    (∑ i,vectorPartial (jacobiSmoothLogVandermonde n δ) i z * jacobiItoDrift n a b θ z i)+
      (1/2 : ℝ)*(∑ i,vectorSecondPartial (jacobiSmoothLogVandermonde n δ) i i z * jacobiItoDiffusion (z i)^2)=
      (4*θ-2)*(∑ i,z i*(1-z i)*(∑ j,((1 : ℝ)/(z i-z j))^2))+
      4*θ*(∑ i,z i*(1-z i)*((∑ j,(1 : ℝ)/(z i-z j))^2-∑ j,((1 : ℝ)/(z i-z j))^2))-
      2*θ*(a+b)*(∑ i,∑ j,z i/(z i-z j)) := by
  let q := fun i => z i*(1-z i)
  let g := fun i => ∑ j,(1 : ℝ)/(z i-z j)
  let H := fun i => ∑ j,((1 : ℝ)/(z i-z j))^2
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
  have hb (i : Fin n) : jacobiItoDrift n a b θ z i=2*θ*(a-(a+b)*z i+2*q i*g i) := by
    have hs : (∑ j ∈ Finset.univ.erase i,2*z i*(1-z i)/(z i-z j))=
        2*q i*(∑ j ∈ Finset.univ.erase i,(1 : ℝ)/(z i-z j)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _hj
      dsimp only [q]
      ring
    simp only [jacobiItoDrift,hs,herase]
  have hs (i : Fin n) : jacobiItoDiffusion (z i)^2=4*q i := by
    simpa only [q,mul_assoc] using jacobiItoDiffusion_sq (z i) ⟨hz.1 i,hz.2 i⟩
  have hr (i : Fin n) : g i*(2*θ*(a-(a+b)*z i+2*q i*g i))+(1/2 : ℝ)*(-H i*(4*q i))=
      (4*θ-2)*(q i*H i)+4*θ*(q i*((g i)^2-H i))+2*θ*a*g i-2*θ*(a+b)*(z i*g i) := by ring
  have hzero : (∑ i,g i)=0 := reciprocal_gap_total_sum_zero n z
  have hw : (∑ i,z i*g i)=∑ i,∑ j,z i/(z i-z j) := by
    simp only [g,Finset.mul_sum,div_eq_mul_inv,one_mul]
  calc
    _ = ∑ i,(g i*(2*θ*(a-(a+b)*z i+2*q i*g i))+(1/2 : ℝ)*(-H i*(4*q i))) := by
      simp only [hp,hpp,hb,hs,Finset.sum_add_distrib,Finset.mul_sum]
    _ = ∑ i,((4*θ-2)*(q i*H i)+4*θ*(q i*((g i)^2-H i))+2*θ*a*g i-2*θ*(a+b)*(z i*g i)) :=
      Finset.sum_congr rfl fun i _ => hr i
    _ = _ := by
      simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,hzero,mul_zero,add_zero,hw]
      rfl
lemma jacobiSmoothLogVandermonde_source_ito_lower (n : ℕ) (a b θ δ : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : (1/2 : ℝ) ≤ θ) (hδ : 0 < δ)
    (z : Fin n → ℝ) (hz : z ∈ Icc (0 : Fin n → ℝ) 1)
    (hgap : ∀ i j,i ≠ j → δ ≤ |z i-z j|) :
    -(2*θ*(a+b)*(n : ℝ)^2+4*θ*(n : ℝ)^3) ≤
      (∑ i,vectorPartial (jacobiSmoothLogVandermonde n δ) i z * jacobiItoDrift n a b θ z i)+
      (1/2 : ℝ)*(∑ i,vectorSecondPartial (jacobiSmoothLogVandermonde n δ) i i z * jacobiItoDiffusion (z i)^2) := by
  have hinj : Function.Injective z := by
    intro i j hij
    by_contra hne
    have hg := hgap i j hne
    rw [hij,sub_self,abs_zero] at hg
    exact (not_le_of_gt hδ) hg
  have hq (i : Fin n) : 0 ≤ z i*(1-z i) :=
    mul_nonneg (hz.1 i) (sub_nonneg.mpr (hz.2 i))
  have hB : 0 ≤ ∑ i,z i*(1-z i)*(∑ j,((1 : ℝ)/(z i-z j))^2) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hq i) (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hfirst := mul_nonneg (show 0 ≤ 4*θ-2 by linarith only [hθ]) hB
  have hcross := mul_le_mul_of_nonneg_left (jacobi_variance_cross_sum_lower n z hinj)
    (show 0 ≤ 4*θ by linarith only [hθ])
  have hweight := mul_le_mul_of_nonneg_left (reciprocal_gap_linear_weighted_sum_le n z hinj)
    (mul_nonneg (show 0 ≤ 2*θ by linarith only [hθ]) (add_nonneg ha hb))
  rw [jacobiSmoothLogVandermonde_source_ito_rate n a b θ δ hδ z hz hgap]
  nlinarith only [hfirst,hcross,hweight]
lemma jacobiSmoothLogVandermonde_source_generator_lower (n : ℕ) (a b θ δ : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : (1/2 : ℝ) ≤ θ) (hδ : 0 < δ)
    (z : Fin n → ℝ) (hz : z ∈ Icc (0 : Fin n → ℝ) 1)
    (hgap : ∀ i j,i ≠ j → δ ≤ |z i-z j|) :
    -(2*θ*(a+b)*(n : ℝ)^2+4*θ*(n : ℝ)^3) ≤
      jacobiGeneratorExpr n a b θ (jacobiSmoothLogVandermonde n δ) z := by
  rw [← jacobi_C2_ito_drift n a b θ _ (jacobiSmoothLogVandermonde_contDiff n δ hδ) z hz]
  exact jacobiSmoothLogVandermonde_source_ito_lower n a b θ δ ha hb hθ hδ z hz hgap
end LaguerreGeneral.Internal
