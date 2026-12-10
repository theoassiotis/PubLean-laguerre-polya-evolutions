module

public import LaguerreEvolution.Internal.JacobiSmoothLogVandermonde
public import LaguerreGeneral.Internal.VandermondeProducts
import Mathlib.Tactic

/-! Actual cube/pair bounds and source Vandermonde agreement for the literal
finite-vector smooth pair-log test. No generator or barrier gate is assumed. -/

public section

open Set Filter
open scoped NNReal BigOperators Topology

namespace LaguerreGeneral.Internal

lemma jacobiSmoothLogVandermonde_nonpos (n : ℕ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (z : Fin n → ℝ) (hz : z ∈ Icc (0 : Fin n → ℝ) 1) :
    jacobiSmoothLogVandermonde n δ z ≤ 0 := by
  apply mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0 : ℝ) ≤ 1/2)
  apply Finset.sum_nonpos
  intro i _hi
  apply Finset.sum_nonpos
  intro j _hj
  apply jacobiSmoothLogGap_nonpos δ hδ hδ1
  have hi0 : (0 : ℝ) ≤ z i := hz.1 i
  have hi1 : z i ≤ (1 : ℝ) := hz.2 i
  have hj0 : (0 : ℝ) ≤ z j := hz.1 j
  have hj1 : z j ≤ (1 : ℝ) := hz.2 j
  exact abs_le.mpr ⟨by linarith only [hi0,hj1],by linarith only [hi1,hj0]⟩
lemma jacobiSmoothLogVandermonde_le_pair (n : ℕ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (z : Fin n → ℝ) (hz : z ∈ Icc (0 : Fin n → ℝ) 1) (i j : Fin n) (hij : i ≠ j) :
    jacobiSmoothLogVandermonde n δ z ≤ jacobiSmoothLogGap δ (z i-z j) := by
  let R := fun k : Fin n => ∑ l ∈ Finset.univ.erase k,jacobiSmoothLogGap δ (z k-z l)
  have hn (k l : Fin n) : jacobiSmoothLogGap δ (z k-z l) ≤ 0 := by
    apply jacobiSmoothLogGap_nonpos δ hδ hδ1
    have hk0 : (0 : ℝ) ≤ z k := hz.1 k
    have hk1 : z k ≤ (1 : ℝ) := hz.2 k
    have hl0 : (0 : ℝ) ≤ z l := hz.1 l
    have hl1 : z l ≤ (1 : ℝ) := hz.2 l
    exact abs_le.mpr ⟨by linarith only [hk0,hl1],by linarith only [hk1,hl0]⟩
  have hRn (k) : R k ≤ 0 := Finset.sum_nonpos fun l _ => hn k l
  have hrow (k l : Fin n) (hkl : k ≠ l) : R k ≤ jacobiSmoothLogGap δ (z k-z l) := by
    have hs : ({l} : Finset (Fin n)) ⊆ Finset.univ.erase k := by
      intro a ha
      rw [Finset.mem_singleton.mp ha]
      exact Finset.mem_erase.mpr ⟨hkl.symm,Finset.mem_univ _⟩
    have h := Finset.sum_le_sum_of_subset_of_nonpos hs (fun a _ _ => hn k a)
    simpa only [Finset.sum_singleton] using h
  have hsum := Finset.sum_le_sum_of_subset_of_nonpos (Finset.subset_univ ({i,j} : Finset (Fin n)))
    (fun k _ _ => hRn k)
  rw [Finset.sum_pair hij] at hsum
  have hs := hsum.trans (add_le_add (hrow i j hij) (hrow j i hij.symm))
  calc
    _ ≤ (1/2)*(jacobiSmoothLogGap δ (z i-z j)+jacobiSmoothLogGap δ (z j-z i)) :=
      mul_le_mul_of_nonneg_left hs (by norm_num)
    _ = _ := by
      rw [show z j-z i= -(z i-z j) by ring,jacobiSmoothLogGap_even]
      ring
lemma jacobiSmoothLogVandermonde_eq_log_source (n : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (z : Fin n → ℝ) (hz : StrictMono z) (hgap : ∀ i j,i ≠ j → δ ≤ |z i-z j|) :
    jacobiSmoothLogVandermonde n δ z=Real.log (vandermondeFactor n z) := by
  have hne (i j : Fin n) (hij : i ≠ j) : z i-z j ≠ 0 := sub_ne_zero.mpr (hz.injective.ne hij)
  have hprod : (∏ i,∏ j ∈ Finset.univ.erase i,|z i-z j|)=(vandermondeFactor n z)^2 := by
    rw [prod_abs_nodal_eq_vandermonde_sq]
    congr 1
    unfold vandermondeFactor
    apply Finset.prod_congr rfl
    intro i _hi
    apply Finset.prod_congr rfl
    intro j hj
    exact abs_of_pos (sub_pos.mpr (hz (Finset.mem_filter.mp hj).2))
  have hlog : Real.log (∏ i,∏ j ∈ Finset.univ.erase i,|z i-z j|)=
      ∑ i,∑ j ∈ Finset.univ.erase i,Real.log |z i-z j| := by
    rw [Real.log_prod (fun i _ => Finset.prod_ne_zero_iff.mpr
      (fun j hj => abs_ne_zero.mpr (hne i j (Finset.mem_erase.mp hj).1.symm)))]
    apply Finset.sum_congr rfl
    intro i _hi
    exact Real.log_prod (fun j hj => abs_ne_zero.mpr (hne i j (Finset.mem_erase.mp hj).1.symm))
  have hf : jacobiSmoothLogVandermonde n δ z=(1/2)*(∑ i,∑ j ∈ Finset.univ.erase i,Real.log |z i-z j|) := by
    unfold jacobiSmoothLogVandermonde
    congr 1
    apply Finset.sum_congr rfl
    intro i _hi
    apply Finset.sum_congr rfl
    intro j hj
    exact (jacobiSmoothLogGap_log_jets δ hδ (z i-z j) (hgap i j (Finset.mem_erase.mp hj).1.symm)).1
  rw [hf,← hlog,hprod,Real.log_pow]
  ring
lemma jacobiSmoothLogVandermonde_initial_lower (n : ℕ) (δ κ : ℝ) (hδ : 0 < δ) (hκ : 0 < κ)
    (hδκ : δ ≤ κ) (z : Fin n → ℝ) (hgap : ∀ i j,i ≠ j → κ ≤ |z i-z j|) :
    (1/2)*(n : ℝ)*((n-1 : ℕ) : ℝ)*Real.log κ ≤ jacobiSmoothLogVandermonde n δ z := by
  have hrow (i : Fin n) : ((n-1 : ℕ) : ℝ)*Real.log κ ≤
      ∑ j ∈ Finset.univ.erase i,jacobiSmoothLogGap δ (z i-z j) := by
    calc
      _ = ∑ _j ∈ Finset.univ.erase i,Real.log κ := by
        simp only [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,
          Fintype.card_fin,nsmul_eq_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j hj
        have hg := hgap i j (Finset.mem_erase.mp hj).1.symm
        rw [(jacobiSmoothLogGap_log_jets δ hδ (z i-z j) (hδκ.trans hg)).1]
        exact Real.log_le_log hκ hg
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hrow i)
  have h := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 1/2)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    jacobiSmoothLogVandermonde,mul_assoc] using h

end LaguerreGeneral.Internal
