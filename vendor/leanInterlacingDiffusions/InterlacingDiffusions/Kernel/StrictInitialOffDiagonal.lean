module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Interlacing order rules out an off-diagonal permutation supported
simultaneously near the diagonal and on the allowed sides of the CDF
indicator. This is a deterministic localisation for the initial trace. -/

@[expose] public section
noncomputable section

open Finset Matrix
open scoped BigOperators

namespace InterlacingDiffusions

/-- At the first moved point of a finite permutation, its image and the
preimage of that point are both strictly later in the order. -/
theorem exists_permutation_oppositely_moved {K : Type*} [Fintype K] [LinearOrder K]
    (π : Equiv.Perm K) (hπ : π ≠ Equiv.refl K) :
    ∃ i j : K, i < π i ∧ i < j ∧ π j = i := by
  let S := (Finset.univ : Finset K).filter fun i => π i ≠ i
  have hS : S.Nonempty := by
    by_contra h
    apply hπ
    ext i
    change π i = i
    by_contra hi
    exact h ⟨i, by simp [S,hi]⟩
  let i := S.min' hS
  have hi : π i ≠ i := (mem_filter.mp (S.min'_mem hS)).2
  have hFixed (j : K) (hj : j < i) : π j = j := by
    by_contra h
    have hjS : j ∈ S := by simp [S,h]
    exact not_le_of_gt hj (S.min'_le j hjS)
  have hip : i < π i := by
    rcases lt_trichotomy i (π i) with hlt | heq | hgt
    · exact hlt
    · exact (hi heq.symm).elim
    · exact (hi (π.injective (hFixed (π i) hgt))).elim
  let j := π.symm i
  have hjp : π j = i := π.apply_symm_apply i
  have hij : i < j := by
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact hlt
    · exact (hi (by simpa [← heq] using hjp)).elim
    · exact (ne_of_gt hgt (hjp.symm.trans (hFixed j hgt))).elim
  exact ⟨i,j,hip,hij,hjp⟩

/-- For every nonidentity term, some assigned terminal column is separated
from its source row in the direction that forces the scalar entry to be
small. The terminal coordinates need only be weakly ordered. -/
theorem exists_permutation_forbidden_gap {K : Type*} [Fintype K] [LinearOrder K]
    (z w : K → ℝ) (hw : Monotone w) (δ : ℝ)
    (hGap : ∀ i j, i < j → 2 * δ < z j - z i)
    (π : Equiv.Perm K) (hπ : π ≠ Equiv.refl K) :
    ∃ i, (i < π i ∧ z i + δ < w (π i)) ∨
      (π i < i ∧ w (π i) < z i - δ) := by
  obtain ⟨i,j,hip,hij,hjp⟩ := exists_permutation_oppositely_moved π hπ
  by_contra h
  have hi : w (π i) ≤ z i + δ := le_of_not_gt fun hh => h ⟨i,Or.inl ⟨hip,hh⟩⟩
  have hji : π j < j := by rwa [hjp]
  have hjip : π j ≤ π i := by rw [hjp]; exact hip.le
  have hj : z j - δ ≤ w (π j) := le_of_not_gt fun hh =>
    h ⟨j,Or.inr ⟨hji,hh⟩⟩
  have hm : w (π j) ≤ w (π i) := hw hjip
  linarith only [hi,hj,hm,hGap i j hij]

/-- The determinant minus its identity term is bounded by one separated
entry per nonidentity permutation and the remaining uniform entry bounds. -/
theorem abs_det_sub_diagonal_le_forbidden_gap {K : Type*} [Fintype K] [LinearOrder K]
    (z w : K → ℝ) (hw : Monotone w) (δ : ℝ)
    (hGap : ∀ i j, i < j → 2 * δ < z j - z i)
    (M : Matrix K K ℝ) {R S : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hEntry : ∀ i j, |M i j| ≤ R)
    (hSeparated : ∀ i j,
      ((i < j ∧ z i + δ < w j) ∨ (j < i ∧ w j < z i - δ)) → |M i j| ≤ S) :
    |M.det - ∏ i, M i i| ≤ (Fintype.card K).factorial * (R ^ (Fintype.card K - 1) * S) := by
  let E : Finset (Equiv.Perm K) := Finset.univ.erase (Equiv.refl K)
  let f : Equiv.Perm K → ℝ := fun π => ((Equiv.Perm.sign π : ℤ) : ℝ) * ∏ j, M (π j) j
  have heq : M.det - ∏ i, M i i = ∑ π ∈ E, f π := by
    rw [Matrix.det_apply']
    change (∑ π, f π) - ∏ i, M i i = _
    rw [← Finset.sum_erase_add _ f (Finset.mem_univ (Equiv.refl K))]
    simp [f,E]
  have hTerm (π : Equiv.Perm K) (hπ : π ∈ E) :
      |f π| ≤ R ^ (Fintype.card K - 1) * S := by
    have hn : π ≠ Equiv.refl K := (Finset.mem_erase.mp hπ).1
    have hns : π.symm ≠ Equiv.refl K := by
      intro he
      exact hn (by simpa using congrArg Equiv.symm he)
    obtain ⟨i,hi⟩ := exists_permutation_forbidden_gap z w hw δ hGap π.symm hns
    let j := π.symm i
    have hj : π j = i := π.apply_symm_apply i
    have hsmall : |M (π j) j| ≤ S := by
      rw [hj]
      exact hSeparated i j hi
    have hs : |((Equiv.Perm.sign π : ℤ) : ℝ)| = 1 := by
      exact_mod_cast Equiv.Perm.sign_abs π
    change |((Equiv.Perm.sign π : ℤ) : ℝ) * ∏ j, M (π j) j| ≤ _
    rw [abs_mul, hs, one_mul, Finset.abs_prod,
      ← Finset.prod_erase_mul _ (fun q => |M (π q) q|) (Finset.mem_univ j)]
    have hrest : (∏ q ∈ (Finset.univ : Finset K).erase j, |M (π q) q|) ≤
        R ^ (Fintype.card K - 1) := by
      simpa only [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
        Finset.card_univ] using Finset.prod_le_prod₀
          (s := (Finset.univ : Finset K).erase j)
          (fun q _ => abs_nonneg (M (π q) q)) (fun q _ => hEntry (π q) q)
    exact mul_le_mul hrest hsmall (abs_nonneg _) (pow_nonneg hR _)
  rw [heq]
  calc
    |∑ π ∈ E, f π| ≤ ∑ π ∈ E, |f π| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _π ∈ E, R ^ (Fintype.card K - 1) * S := Finset.sum_le_sum hTerm
    _ = E.card * (R ^ (Fintype.card K - 1) * S) := by simp
    _ ≤ (Fintype.card K).factorial * (R ^ (Fintype.card K - 1) * S) := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (pow_nonneg hR _) hS)
      exact_mod_cast (Finset.card_le_univ E).trans_eq Fintype.card_perm

end InterlacingDiffusions
