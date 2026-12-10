module

public import LaguerreGeneral.Internal.ResiduePolynomial
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
open Finset Matrix

namespace LaguerreGeneral.Internal

/-- The literal ordered-pair Vandermonde factor occurring in the source density. -/
noncomputable def vandermondeFactor (n : ℕ) (z : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j), (z j - z i)

lemma det_vandermonde_eq_factor (n : ℕ) (z : Fin n → ℝ) :
    (Matrix.vandermonde z).det = vandermondeFactor n z := by
  rw [Matrix.det_vandermonde]
  unfold vandermondeFactor
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  ext j
  simp only [Finset.mem_Ioi, Finset.mem_filter, Finset.mem_univ, true_and]

lemma vandermondeFactor_pos (n : ℕ) (z : Fin n → ℝ) (hz : StrictMono z) :
    0 < vandermondeFactor n z := by
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  intro j hj
  exact sub_pos.mpr (hz (Finset.mem_filter.mp hj).2)

/-- Every unordered pair occurs twice in the product of the absolute nodal denominators. -/
lemma prod_abs_nodal_eq_vandermonde_sq (n : ℕ) (z : Fin n → ℝ) :
    (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, |z i - z j|) =
      (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j), |z j - z i|) ^ 2 := by
  let F : Fin n → Fin n → ℝ := fun i j => if i < j then |z j - z i| else 1
  have hrow (i : Fin n) : (∏ j ∈ Finset.univ.erase i, |z i - z j|) =
      ∏ j : Fin n, F i j * F j i := by
    conv_rhs => rw [← Finset.prod_erase Finset.univ (a := i)
      (f := fun j => F i j * F j i) (by simp only [F, lt_self_iff_false, ite_false, mul_one])]
    apply Finset.prod_congr rfl
    intro j hj
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    rcases lt_or_gt_of_ne hne with h | h
    · simp only [F, h, not_lt_of_gt h, ite_true, ite_false, one_mul]
    · simp only [F, h, not_lt_of_gt h, ite_true, ite_false, mul_one]
      exact abs_sub_comm (z i) (z j)
  simp_rw [hrow, Finset.prod_mul_distrib]
  have hswap : (∏ i : Fin n, ∏ j : Fin n, F j i) = ∏ i : Fin n, ∏ j : Fin n, F i j :=
    Finset.prod_comm
  rw [hswap, ← sq]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  exact (Finset.prod_filter _ _).symm

lemma prod_abs_nodeDenominatorExpr (n : ℕ) (z : Fin (n + 1) → ℝ)
    (hz : StrictMono z) :
    (∏ i, |nodeDenominatorExpr n z i|) = (vandermondeFactor (n + 1) z) ^ 2 := by
  unfold nodeDenominatorExpr
  simp_rw [Finset.abs_prod]
  rw [prod_abs_nodal_eq_vandermonde_sq]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j hj
  exact abs_of_pos (sub_pos.mpr (hz (Finset.mem_filter.mp hj).2))

lemma vandermondeFactor_succ (n : ℕ) (z : Fin (n + 1) → ℝ) :
    vandermondeFactor (n + 1) z =
      vandermondeFactor n (fun i => z i.castSucc) *
        ∏ i : Fin n, (z (Fin.last n) - z i.castSucc) := by
  unfold vandermondeFactor
  simp_rw [Finset.prod_filter]
  rw [Fin.prod_univ_castSucc]
  have hlast : (∏ j : Fin (n + 1), if Fin.last n < j then z j - z (Fin.last n) else 1) = 1 := by
    apply Finset.prod_eq_one
    intro j _
    simp only [not_lt_of_ge j.le_last, ite_false]
  rw [hlast, mul_one]
  simp_rw [Fin.prod_univ_castSucc]
  simp only [Fin.castSucc_lt_last, ↓reduceIte, Fin.castSucc_lt_castSucc_iff]
  rw [Finset.prod_mul_distrib]

lemma nodeDenominatorExpr_last (n : ℕ) (z : Fin (n + 1) → ℝ) :
    nodeDenominatorExpr n z (Fin.last n) = ∏ i : Fin n, (z (Fin.last n) - z i.castSucc) := by
  rw [nodeDenominatorExpr, prod_erase_eq_succAbove]
  simp only [Fin.succAbove_last]

/-- The first n nodal denominators contribute one Vandermonde from each upper-node family. -/
lemma prod_abs_nodeDenominatorExpr_castSucc (n : ℕ) (x : Fin (n + 1) → ℝ)
    (hx : StrictMono x) :
    (∏ j : Fin n, |nodeDenominatorExpr n x j.castSucc|) =
      vandermondeFactor n (fun j => x j.castSucc) * vandermondeFactor (n + 1) x := by
  have hlast : 0 < nodeDenominatorExpr n x (Fin.last n) := by
    rw [nodeDenominatorExpr_last]
    exact Finset.prod_pos (fun i _ => sub_pos.mpr (hx (Fin.castSucc_lt_last i)))
  have hprod := prod_abs_nodeDenominatorExpr n x hx
  rw [Fin.prod_univ_castSucc, abs_of_pos hlast] at hprod
  have hv := vandermondeFactor_succ n x
  rw [← nodeDenominatorExpr_last] at hv
  apply mul_right_cancel₀ hlast.ne'
  calc
    (∏ j : Fin n, |nodeDenominatorExpr n x j.castSucc|) *
        nodeDenominatorExpr n x (Fin.last n) = (vandermondeFactor (n + 1) x) ^ 2 := hprod
    _ = (vandermondeFactor n (fun j => x j.castSucc) * vandermondeFactor (n + 1) x) *
        nodeDenominatorExpr n x (Fin.last n) := by rw [hv]; ring

end LaguerreGeneral.Internal
