module

public import LaguerreEvolution.Internal.LaguerreTraceExit
public import LaguerreEvolution.Internal.JacobiLogVandermondeBounds
import Mathlib.Tactic

/-! Actual smooth log-Vandermonde bounds inside a nonnegative trace cap.
Centering each pair-log by log R yields nonpositive terms, including at
noninteger cutoff contact and for all finite dimensions. -/

public section

open Set
open scoped BigOperators

namespace LaguerreGeneral.Internal

lemma smoothLogGap_le_log_cap (δ R : ℝ) (hδ : 0 < δ) (hR : 0 < R)
    (hδR : δ ≤ R) (x : ℝ) (hx : |x| ≤ R) :
    jacobiSmoothLogGap δ x ≤ Real.log R := by
  have hx2 : x^2 ≤ R^2 := by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg x) hR.le).mpr hx
  have hbase : δ^2/4 ≤ R^2 := by
    have hh := (sq_le_sq₀ hδ.le hR.le).mpr hδR
    nlinarith only [hh,sq_nonneg δ]
  have hw0 := Real.smoothTransition.nonneg (4*x^2/δ^2-1)
  have hw1 := Real.smoothTransition.le_one (4*x^2/δ^2-1)
  have hp := mul_nonneg hw0 (sub_nonneg.mpr hx2)
  have hq := mul_nonneg (sub_nonneg.mpr hw1) (sub_nonneg.mpr hbase)
  have hsq : jacobiLogGapSquare δ x ≤ R^2 := by
    dsimp only [jacobiLogGapSquare]
    nlinarith only [hp,hq]
  have hl := Real.log_le_log (jacobiLogGapSquare_pos δ hδ x) hsq
  rw [Real.log_pow] at hl
  norm_num at hl
  dsimp only [jacobiSmoothLogGap]
  linarith only [hl]

lemma smoothLogV_centered_pair_sum (n : ℕ) (δ U : ℝ) (z : Fin n → ℝ) :
    (1/2 : ℝ)*(∑ i,∑ j ∈ Finset.univ.erase i,(jacobiSmoothLogGap δ (z i-z j)-U))=
      jacobiSmoothLogVandermonde n δ z-(1/2 : ℝ)*(n : ℝ)*((n-1 : ℕ) : ℝ)*U := by
  have hc : (∑ i : Fin n,∑ _j ∈ Finset.univ.erase i,U)=(n : ℝ)*((n-1 : ℕ) : ℝ)*U := by
    simp only [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    ring
  simp only [Finset.sum_sub_distrib,hc,jacobiSmoothLogVandermonde]
  ring

lemma half_nonpositive_symmetric_pair_sum_le (n : ℕ) (A : Fin n → Fin n → ℝ)
    (hA : ∀ i j,A i j ≤ 0) (hAsym : ∀ i j,A j i=A i j)
    (i j : Fin n) (hij : i ≠ j) :
    (1/2 : ℝ)*(∑ k,∑ l ∈ Finset.univ.erase k,A k l) ≤ A i j := by
  let F := fun k : Fin n => ∑ l ∈ Finset.univ.erase k,A k l
  have hFn (k) : F k ≤ 0 := Finset.sum_nonpos fun l _ => hA k l
  have hrow (k l : Fin n) (hkl : k ≠ l) : F k ≤ A k l := by
    have hs : ({l} : Finset (Fin n)) ⊆ Finset.univ.erase k := by
      intro a ha
      rw [Finset.mem_singleton.mp ha]
      exact Finset.mem_erase.mpr ⟨hkl.symm,Finset.mem_univ _⟩
    have hh := Finset.sum_le_sum_of_subset_of_nonpos hs (fun a _ _ => hA k a)
    simpa only [Finset.sum_singleton] using hh
  have hh := Finset.sum_le_sum_of_subset_of_nonpos (Finset.subset_univ ({i,j} : Finset (Fin n)))
    (fun k _ _ => hFn k)
  rw [Finset.sum_pair hij] at hh
  have hs := hh.trans (add_le_add (hrow i j hij) (hrow j i hij.symm))
  have hm := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 1/2)
  rw [hAsym i j] at hm
  nlinarith only [hm]

lemma smoothLogV_trace_cap_centered_nonpos (n : ℕ) (δ R : ℝ)
    (hδ : 0 < δ) (hR : 0 < R) (hδR : δ ≤ R)
    (z : Fin n → ℝ) (hz : ∀ i,0 ≤ z i) (htrace : laguerreTrace n z ≤ R) :
    jacobiSmoothLogVandermonde n δ z-(1/2 : ℝ)*(n : ℝ)*((n-1 : ℕ) : ℝ)*Real.log R ≤ 0 := by
  rw [← smoothLogV_centered_pair_sum]
  apply mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0 : ℝ) ≤ 1/2)
  apply Finset.sum_nonpos
  intro i _
  apply Finset.sum_nonpos
  intro j _
  apply sub_nonpos.mpr
  apply smoothLogGap_le_log_cap δ R hδ hR hδR
  have hi := (laguerreTrace_coordinate_le n z hz i).trans htrace
  have hj := (laguerreTrace_coordinate_le n z hz j).trans htrace
  exact abs_le.mpr ⟨by linarith only [hz i,hj],by linarith only [hi,hz j]⟩

lemma smoothLogV_trace_cap_centered_le_pair (n : ℕ) (δ R : ℝ)
    (hδ : 0 < δ) (hR : 0 < R) (hδR : δ ≤ R)
    (z : Fin n → ℝ) (hz : ∀ i,0 ≤ z i) (htrace : laguerreTrace n z ≤ R)
    (i j : Fin n) (hij : i ≠ j) :
    jacobiSmoothLogVandermonde n δ z-(1/2 : ℝ)*(n : ℝ)*((n-1 : ℕ) : ℝ)*Real.log R ≤
      jacobiSmoothLogGap δ (z i-z j)-Real.log R := by
  rw [← smoothLogV_centered_pair_sum]
  apply half_nonpositive_symmetric_pair_sum_le n (fun k l => jacobiSmoothLogGap δ (z k-z l)-Real.log R)
    _ _ i j hij
  · intro k l
    apply sub_nonpos.mpr
    apply smoothLogGap_le_log_cap δ R hδ hR hδR
    have hk := (laguerreTrace_coordinate_le n z hz k).trans htrace
    have hl := (laguerreTrace_coordinate_le n z hz l).trans htrace
    exact abs_le.mpr ⟨by linarith only [hz k,hl],by linarith only [hk,hz l]⟩
  · intro k l
    rw [show z l-z k= -(z k-z l) by ring,jacobiSmoothLogGap_even]

end LaguerreGeneral.Internal
