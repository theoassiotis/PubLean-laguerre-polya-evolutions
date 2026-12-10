module

public import LaguerreEvolution.Internal.JacobiSmoothLogGap
import Mathlib.Tactic

/-! Literal global C² symmetric pair-log tests, with actual double-sum
representation and permutation/subsingleton identities. -/

@[expose] public section

open Set Filter
open scoped NNReal BigOperators Topology

namespace LaguerreGeneral.Internal

noncomputable def jacobiSmoothLogVandermonde (n : ℕ) (δ : ℝ) (z : Fin n → ℝ) : ℝ :=
  (1/2)*∑ i,∑ j ∈ Finset.univ.erase i,jacobiSmoothLogGap δ (z i-z j)
lemma jacobiSmoothLogVandermonde_contDiff (n : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ContDiff ℝ 2 (jacobiSmoothLogVandermonde n δ) := by
  unfold jacobiSmoothLogVandermonde
  apply contDiff_const.mul
  apply ContDiff.sum
  intro i _hi
  apply ContDiff.sum
  intro j _hj
  simpa only [Function.comp_def,Pi.sub_apply] using (jacobiSmoothLogGap_contDiff δ hδ).comp
    ((contDiff_apply ℝ (fun _ : Fin n => ℝ) i).sub (contDiff_apply ℝ (fun _ : Fin n => ℝ) j))
lemma jacobiSmoothLogVandermonde_eq_double_sum (n : ℕ) (δ : ℝ) (z : Fin n → ℝ) :
    jacobiSmoothLogVandermonde n δ z=
      (1/2)*((∑ i,∑ j,jacobiSmoothLogGap δ (z i-z j))-n*jacobiSmoothLogGap δ 0) := by
  have hrow (i : Fin n) : (∑ j ∈ Finset.univ.erase i,jacobiSmoothLogGap δ (z i-z j))=
      (∑ j,jacobiSmoothLogGap δ (z i-z j))-jacobiSmoothLogGap δ 0 := by
    have h := Finset.sum_erase_add Finset.univ (fun j => jacobiSmoothLogGap δ (z i-z j)) (Finset.mem_univ i)
    simp only [sub_self] at h
    linarith only [h]
  unfold jacobiSmoothLogVandermonde
  simp only [hrow,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
lemma jacobiSmoothLogVandermonde_perm (n : ℕ) (δ : ℝ) (z : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    jacobiSmoothLogVandermonde n δ (fun i => z (σ i))=jacobiSmoothLogVandermonde n δ z := by
  rw [jacobiSmoothLogVandermonde_eq_double_sum,jacobiSmoothLogVandermonde_eq_double_sum]
  have hr (i : Fin n) : (∑ j,jacobiSmoothLogGap δ (z (σ i)-z (σ j)))=
      ∑ j,jacobiSmoothLogGap δ (z (σ i)-z j) :=
    Fintype.sum_equiv σ _ _ (fun _ => rfl)
  simp only [hr]
  congr 2
  exact Fintype.sum_equiv σ _ _ (fun _ => rfl)
lemma jacobiSmoothLogVandermonde_subsingleton (n : ℕ) [Subsingleton (Fin n)] (δ : ℝ) (z : Fin n → ℝ) :
    jacobiSmoothLogVandermonde n δ z=0 := by
  have hz (i : Fin n) : (∑ j ∈ Finset.univ.erase i,jacobiSmoothLogGap δ (z i-z j))=0 := by
    apply Finset.sum_eq_zero
    intro j hj
    exact False.elim ((Finset.mem_erase.mp hj).1 (Subsingleton.elim j i))
  simp only [jacobiSmoothLogVandermonde,hz,Finset.sum_const_zero,mul_zero]

end LaguerreGeneral.Internal
