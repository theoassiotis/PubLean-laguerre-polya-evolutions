module

public import LaguerreGeneral.Definitions
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
open Polynomial Finset

namespace LaguerreGeneral.Internal

/-- Algebraic residue coordinates for the interlacing-to-simplex change of variables.
The source link is still the literal Dixon–Anderson integral, not this map by definition. -/
noncomputable def residueWeightExpr (n : ℕ) (x : Fin (n + 1) → ℝ)
    (y : Fin n → ℝ) (j : Fin (n + 1)) : ℝ :=
  (Lagrange.nodal Finset.univ y).eval (x j) /
    ∏ k ∈ Finset.univ.erase j, (x j - x k)

lemma residueWeightExpr_eq_prod (n : ℕ) (x : Fin (n + 1) → ℝ)
    (y : Fin n → ℝ) (j : Fin (n + 1)) :
    residueWeightExpr n x y j =
      (∏ i : Fin n, (x j - y i)) / ∏ k ∈ Finset.univ.erase j, (x j - x k) := by
  rw [residueWeightExpr, Lagrange.eval_nodal]

lemma lower_nodal_degree_lt (n : ℕ) (y : Fin n → ℝ) :
    (Lagrange.nodal Finset.univ y).degree < (Finset.univ : Finset (Fin (n + 1))).card := by
  simp only [Lagrange.degree_nodal, Finset.card_univ, Fintype.card_fin]
  exact_mod_cast Nat.lt_succ_self n

/-- The weights sum to one by the top-coefficient form of Lagrange interpolation. -/
lemma residueWeightExpr_sum (n : ℕ) (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (y : Fin n → ℝ) : ∑ j : Fin (n + 1), residueWeightExpr n x y j = 1 := by
  have hc := Lagrange.coeff_eq_sum (s := Finset.univ) (v := x)
    (P := Lagrange.nodal Finset.univ y) hx.injective.injOn (lower_nodal_degree_lt n y)
  have hcoeff : (Lagrange.nodal Finset.univ y).coeff n = 1 := by
    have hm := (Lagrange.nodal_monic (s := Finset.univ) (v := y)).coeff_natDegree
    simpa only [Lagrange.natDegree_nodal, Finset.card_univ, Fintype.card_fin] using hm
  simpa only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel,
    hcoeff, residueWeightExpr] using hc.symm

/-- Reconstructing the lower characteristic polynomial from its residue weights. -/
lemma lower_nodal_eq_residue_sum (n : ℕ) (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (y : Fin n → ℝ) :
    Lagrange.nodal Finset.univ y = ∑ j : Fin (n + 1),
      Polynomial.C (residueWeightExpr n x y j) * Lagrange.nodal (Finset.univ.erase j) x := by
  rw [Lagrange.eq_interpolate (s := Finset.univ) (v := x) hx.injective.injOn
    (lower_nodal_degree_lt n y), Lagrange.interpolate_eq_sum]
  rfl

/-- Reindexing a product with one omitted node by the order-preserving skip map. -/
lemma prod_erase_eq_succAbove (n : ℕ) (f : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    (∏ k ∈ Finset.univ.erase j, f k) = ∏ i : Fin n, f (j.succAbove i) := by
  symm
  apply Finset.prod_bij (fun i _ => j.succAbove i)
  · intro i _
    exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne j i, Finset.mem_univ _⟩
  · intro a _ b _ hab
    exact Fin.succAbove_right_injective hab
  · intro k hk
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hk).1
    exact ⟨i, Finset.mem_univ _, hi⟩
  · intro i _
    rfl

/-- Factor-wise quotient form, useful for checking every residue sign. -/
lemma residueWeightExpr_eq_prod_div (n : ℕ) (x : Fin (n + 1) → ℝ)
    (y : Fin n → ℝ) (j : Fin (n + 1)) :
    residueWeightExpr n x y j =
      ∏ i : Fin n, (x j - y i) / (x j - x (j.succAbove i)) := by
  rw [residueWeightExpr_eq_prod, prod_erase_eq_succAbove, Finset.prod_div_distrib]

/-- Closed interlacing gives nonnegative simplex weights. -/
lemma residueWeightExpr_nonneg (n : ℕ) (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (y : Fin n → ℝ) (hy : y ∈ interlacingRegion n x) (j : Fin (n + 1)) :
    0 ≤ residueWeightExpr n x y j := by
  rw [residueWeightExpr_eq_prod_div]
  apply Finset.prod_nonneg
  intro i _
  by_cases hij : i.castSucc < j
  · rw [Fin.succAbove_of_castSucc_lt _ _ hij]
    apply div_nonneg
    · exact sub_nonneg.mpr ((hy i).2.trans (hx.monotone (Fin.castSucc_lt_iff_succ_le.mp hij)))
    · exact (sub_pos.mpr (hx hij)).le
  · have hji : j ≤ i.castSucc := le_of_not_gt hij
    rw [Fin.succAbove_of_le_castSucc _ _ hji]
    apply div_nonneg_of_nonpos
    · exact sub_nonpos.mpr ((hx.monotone hji).trans (hy i).1)
    · exact (sub_neg.mpr (hx (hji.trans_lt Fin.castSucc_lt_succ))).le

/-- Strict interlacing gives positive simplex weights. -/
lemma residueWeightExpr_pos (n : ℕ) (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (y : Fin n → ℝ) (hy : ∀ i, x i.castSucc < y i ∧ y i < x i.succ)
    (j : Fin (n + 1)) : 0 < residueWeightExpr n x y j := by
  rw [residueWeightExpr_eq_prod_div]
  apply Finset.prod_pos
  intro i _
  by_cases hij : i.castSucc < j
  · rw [Fin.succAbove_of_castSucc_lt _ _ hij]
    apply div_pos
    · exact sub_pos.mpr ((hy i).2.trans_le (hx.monotone (Fin.castSucc_lt_iff_succ_le.mp hij)))
    · exact sub_pos.mpr (hx hij)
  · have hji : j ≤ i.castSucc := le_of_not_gt hij
    rw [Fin.succAbove_of_le_castSucc _ _ hji]
    apply div_pos_of_neg_of_neg
    · exact sub_neg.mpr ((hx.monotone hji).trans_lt (hy i).1)
    · exact sub_neg.mpr (hx (hji.trans_lt Fin.castSucc_lt_succ))

/-- Every residue lies in [0,1] on the closed interlacing box. -/
lemma residueWeightExpr_mem_Icc (n : ℕ) (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (y : Fin n → ℝ) (hy : y ∈ interlacingRegion n x) (j : Fin (n + 1)) :
    residueWeightExpr n x y j ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact residueWeightExpr_nonneg n x hx y hy j
  · calc
      residueWeightExpr n x y j ≤ ∑ k : Fin (n + 1), residueWeightExpr n x y k :=
        Finset.single_le_sum (fun k _ => residueWeightExpr_nonneg n x hx y hy k)
          (Finset.mem_univ j)
      _ = 1 := residueWeightExpr_sum n x hx y

/-- Within the strict interlacing chamber, equal residues determine the same ordered roots. -/
lemma residueWeightExpr_injective (n : ℕ) (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (y z : Fin n → ℝ)
    (hy : ∀ i, x i.castSucc < y i ∧ y i < x i.succ)
    (hz : ∀ i, x i.castSucc < z i ∧ z i < x i.succ)
    (hw : residueWeightExpr n x y = residueWeightExpr n x z) : y = z := by
  have hpoly : Lagrange.nodal Finset.univ y = Lagrange.nodal Finset.univ z := by
    rw [lower_nodal_eq_residue_sum n x hx y, lower_nodal_eq_residue_sum n x hx z, hw]
  funext i
  have hev : (Lagrange.nodal Finset.univ z).eval (y i) = 0 := by
    rw [← hpoly]
    exact Lagrange.eval_nodal_at_node (Finset.mem_univ i)
  rw [Lagrange.eval_nodal, Finset.prod_eq_zero_iff] at hev
  obtain ⟨k, _, hk⟩ := hev
  have heq : y i = z k := sub_eq_zero.mp hk
  rcases lt_trichotomy k i with hki | rfl | hik
  · have hlt : z k < y i :=
      ((hz k).2.trans_le (hx.monotone (Fin.castSucc_lt_iff_succ_le.mp hki))).trans (hy i).1
    linarith only [hlt, heq]
  · exact heq
  · have hlt : y i < z k :=
      ((hy i).2.trans_le (hx.monotone (Fin.castSucc_lt_iff_succ_le.mp hik))).trans (hz k).1
    linarith only [hlt, heq]

/-- Every fixed-node residue coordinate is continuous in the lower coordinates. -/
lemma continuous_residueWeightExpr (n : ℕ) (x : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    Continuous (fun y : Fin n → ℝ => residueWeightExpr n x y j) := by
  simp_rw [residueWeightExpr_eq_prod]
  fun_prop

end LaguerreGeneral.Internal
