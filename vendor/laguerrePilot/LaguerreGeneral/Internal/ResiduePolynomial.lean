module

public import LaguerreGeneral.Internal.ResidueCoordinates
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
open Polynomial Finset

namespace LaguerreGeneral.Internal

noncomputable def nodeDenominatorExpr (n : ℕ) (x : Fin (n + 1) → ℝ)
    (j : Fin (n + 1)) : ℝ :=
  ∏ k ∈ Finset.univ.erase j, (x j - x k)

lemma nodeDenominatorExpr_ne_zero (n : ℕ) (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (j : Fin (n + 1)) : nodeDenominatorExpr n x j ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro k hk
  exact sub_ne_zero.mpr (hx.injective.ne (Finset.mem_erase.mp hk).1.symm)

/-- The polynomial reconstructed from weights; no roots or inverse map are chosen here. -/
noncomputable def residuePolynomial (n : ℕ) (x : Fin (n + 1) → ℝ)
    (w : Fin (n + 1) → ℝ) : Polynomial ℝ :=
  ∑ j : Fin (n + 1), Polynomial.C (w j) * Lagrange.nodal (Finset.univ.erase j) x

lemma residuePolynomial_eval_node (n : ℕ) (x : Fin (n + 1) → ℝ)
    (w : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    (residuePolynomial n x w).eval (x j) = w j * nodeDenominatorExpr n x j := by
  simp only [residuePolynomial, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  rw [Finset.sum_eq_single j]
  · rw [Lagrange.eval_nodal]
    rfl
  · intro k _ hkj
    rw [Lagrange.eval_nodal_at_node (Finset.mem_erase.mpr ⟨hkj.symm, Finset.mem_univ j⟩), mul_zero]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

/-- The adjacent nodal derivatives have opposite signs. -/
lemma nodeDenominatorExpr_adjacent_mul_neg (n : ℕ) (x : Fin (n + 1) → ℝ)
    (hx : StrictMono x) (i : Fin n) :
    nodeDenominatorExpr n x i.castSucc * nodeDenominatorExpr n x i.succ < 0 := by
  let a := i.castSucc
  let b := i.succ
  have hab : a < b := Fin.castSucc_lt_succ
  have hxa := hx hab
  have hprod : 0 < ∏ k ∈ (Finset.univ.erase a).erase b,
      ((x a - x k) * (x b - x k)) := by
    apply Finset.prod_pos
    intro k hk
    have hka : k ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hkb : k ≠ b := (Finset.mem_erase.mp hk).1
    by_cases hleft : k < a
    · exact mul_pos (sub_pos.mpr (hx hleft)) (sub_pos.mpr (hx (hleft.trans hab)))
    · have hright : b < k := by
        have ha : k.val ≠ i.val := fun h => hka (Fin.ext h)
        have hb : k.val ≠ i.val + 1 := fun h => hkb (Fin.ext h)
        have hh : ¬ k.val < i.val := hleft
        change i.val + 1 < k.val
        omega
      exact mul_pos_of_neg_of_neg (sub_neg.mpr (hx (hab.trans hright)))
        (sub_neg.mpr (hx hright))
  have hpair : nodeDenominatorExpr n x a * nodeDenominatorExpr n x b =
      ((x a - x b) * (x b - x a)) *
        ∏ k ∈ (Finset.univ.erase a).erase b, ((x a - x k) * (x b - x k)) := by
    unfold nodeDenominatorExpr
    rw [← Finset.mul_prod_erase (Finset.univ.erase a) _
      (Finset.mem_erase.mpr ⟨hab.ne', Finset.mem_univ b⟩)]
    rw [← Finset.mul_prod_erase (Finset.univ.erase b) _
      (Finset.mem_erase.mpr ⟨hab.ne, Finset.mem_univ a⟩)]
    rw [Finset.erase_right_comm (s := Finset.univ) (a := b) (b := a)]
    rw [Finset.prod_mul_distrib]
    ring
  rw [hpair]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hxa) (sub_pos.mpr hxa)) hprod

/-- A strict sign change supplies an interior polynomial root. -/
lemma exists_root_between_of_mul_neg (P : Polynomial ℝ) (a b : ℝ) (hab : a < b)
    (hneg : P.eval a * P.eval b < 0) :
    ∃ t : ℝ, a < t ∧ t < b ∧ P.eval t = 0 := by
  have hcont : ContinuousOn (fun t => P.eval t) (Set.Icc a b) := P.continuous.continuousOn
  have hroot : ∃ t ∈ Set.Icc a b, P.eval t = 0 := by
    rcases mul_neg_iff.mp hneg with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact intermediate_value_Icc' hab.le hcont ⟨hb.le, ha.le⟩
    · exact intermediate_value_Icc hab.le hcont ⟨ha.le, hb.le⟩
  obtain ⟨t, ht, hzero⟩ := hroot
  have hta : t ≠ a := by
    intro h
    rw [h] at hzero
    simp only [hzero, zero_mul, lt_self_iff_false] at hneg
  have htb : t ≠ b := by
    intro h
    rw [h] at hzero
    simp only [hzero, mul_zero, lt_self_iff_false] at hneg
  exact ⟨t, lt_of_le_of_ne ht.1 hta.symm, lt_of_le_of_ne ht.2 htb, hzero⟩

/-- Positive weights give one root in each strict interlacing interval. -/
lemma residuePolynomial_root_each_interval (n : ℕ) (x : Fin (n + 1) → ℝ)
    (hx : StrictMono x) (w : Fin (n + 1) → ℝ) (hw : ∀ j, 0 < w j) (i : Fin n) :
    ∃ t : ℝ, x i.castSucc < t ∧ t < x i.succ ∧
      (residuePolynomial n x w).eval t = 0 := by
  apply exists_root_between_of_mul_neg _ _ _ (hx Fin.castSucc_lt_succ)
  rw [residuePolynomial_eval_node, residuePolynomial_eval_node]
  have h := mul_neg_of_pos_of_neg (mul_pos (hw i.castSucc) (hw i.succ))
    (nodeDenominatorExpr_adjacent_mul_neg n x hx i)
  convert h using 1
  ring

lemma nodal_erase_natDegree (n : ℕ) (x : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    (Lagrange.nodal (Finset.univ.erase j) x).natDegree = n := by
  rw [Lagrange.natDegree_nodal, Finset.card_erase_of_mem (Finset.mem_univ j),
    Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]

lemma residuePolynomial_natDegree_le (n : ℕ) (x : Fin (n + 1) → ℝ)
    (w : Fin (n + 1) → ℝ) : (residuePolynomial n x w).natDegree ≤ n := by
  unfold residuePolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j _
  exact (Polynomial.natDegree_C_mul_le _ _).trans (nodal_erase_natDegree n x j).le

lemma residuePolynomial_coeff_top (n : ℕ) (x : Fin (n + 1) → ℝ)
    (w : Fin (n + 1) → ℝ) : (residuePolynomial n x w).coeff n = ∑ j, w j := by
  have hc (j : Fin (n + 1)) : (Lagrange.nodal (Finset.univ.erase j) x).coeff n = 1 := by
    have hm := (Lagrange.nodal_monic (s := Finset.univ.erase j) (v := x)).coeff_natDegree
    simpa only [nodal_erase_natDegree] using hm
  simp only [residuePolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, hc, mul_one]

lemma residuePolynomial_monic (n : ℕ) (x : Fin (n + 1) → ℝ)
    (w : Fin (n + 1) → ℝ) (hw : ∑ j, w j = 1) : (residuePolynomial n x w).Monic := by
  apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one n (residuePolynomial_natDegree_le n x w)
  rw [residuePolynomial_coeff_top, hw]

lemma residuePolynomial_natDegree (n : ℕ) (x : Fin (n + 1) → ℝ)
    (w : Fin (n + 1) → ℝ) (hw : ∑ j, w j = 1) : (residuePolynomial n x w).natDegree = n := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (residuePolynomial_natDegree_le n x w)
  rw [residuePolynomial_coeff_top, hw]
  exact one_ne_zero

/-- Every positive weight vector of total mass one has exactly one strict interlacing tuple.
This is a proved algebraic inverse theorem, not an assumed change-of-variables identity. -/
lemma residueWeightExpr_existsUnique (n : ℕ) (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (w : Fin (n + 1) → ℝ) (hw : ∀ j, 0 < w j) (hsum : ∑ j, w j = 1) :
    ∃! y : Fin n → ℝ,
      (∀ i, x i.castSucc < y i ∧ y i < x i.succ) ∧ residueWeightExpr n x y = w := by
  choose y hy0 hy1 hyroot using residuePolynomial_root_each_interval n x hx w hw
  have hy : ∀ i, x i.castSucc < y i ∧ y i < x i.succ := fun i => ⟨hy0 i, hy1 i⟩
  have hys : StrictMono y := by
    intro i j hij
    exact ((hy1 i).trans_le (hx.monotone (Fin.castSucc_lt_iff_succ_le.mp hij))).trans (hy0 j)
  have hm := residuePolynomial_monic n x w hsum
  have hd : (residuePolynomial n x w).degree = (n : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hm.ne_zero, residuePolynomial_natDegree n x w hsum]
  have hpoly : residuePolynomial n x w = Lagrange.nodal Finset.univ y := by
    apply Polynomial.eq_of_degree_le_of_eval_index_eq (s := Finset.univ) hys.injective.injOn
    · rw [hd, Finset.card_univ, Fintype.card_fin]
    · rw [hd, Lagrange.degree_nodal, Finset.card_univ, Fintype.card_fin]
    · rw [hm.leadingCoeff, (Lagrange.nodal_monic (s := Finset.univ) (v := y)).leadingCoeff]
    · intro i _
      rw [hyroot i, Lagrange.eval_nodal_at_node (Finset.mem_univ i)]
  have heq : residueWeightExpr n x y = w := by
    funext j
    unfold residueWeightExpr
    rw [← hpoly, residuePolynomial_eval_node]
    exact mul_div_cancel_right₀ (w j) (nodeDenominatorExpr_ne_zero n x hx j)
  refine ⟨y, ⟨hy, heq⟩, ?_⟩
  intro z hz
  exact residueWeightExpr_injective n x hx z y hz.1 hy (hz.2.trans heq.symm)

end LaguerreGeneral.Internal
