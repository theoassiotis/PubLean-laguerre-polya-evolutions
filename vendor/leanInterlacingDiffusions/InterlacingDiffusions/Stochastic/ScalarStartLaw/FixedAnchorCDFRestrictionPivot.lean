module

public import InterlacingDiffusions.Kernel.CoalescingCDFCollision

/-! Positive diagonal pivot identities for omission of a terminal constraint
from the source coalescing CDF determinant. -/

@[expose] public section
noncomputable section
open Set Function
open scoped Matrix

namespace InterlacingDiffusions

/-- The Proposition 2.5 matrix with arbitrary scalar threshold state and
the literal source strict indicator. -/
def rankCDFMatrix {β : Type*} {n : ℕ} (F : Fin n → β → ℝ) (v : Fin n → β) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => F i (v j) - if i < j then 1 else 0

def rankCDFDet {β : Type*} {n : ℕ} (F : Fin n → β → ℝ) (v : Fin n → β) : ℝ :=
  (rankCDFMatrix F v).det

theorem rankCDFDet_eq_coalescingCDFDet {n : ℕ} (F : ℝ → ℝ → ℝ) (x v : Fin n → ℝ) :
    rankCDFDet (F ∘ x) v = coalescingCDFDet F x v := rfl

private theorem det_updateCol_diagonal_single {n : ℕ}
    (M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (p : Fin (n+1)) :
    (M.updateCol p (Pi.single p 1)).det = (M.submatrix p.succAbove p.succAbove).det := by
  rw [← Matrix.det_transpose (M.updateCol p _), ← Matrix.updateRow_transpose,
    det_updateRow_diagonal_single, ← Matrix.transpose_submatrix, Matrix.det_transpose]

private theorem rankCDFMatrix_submatrix {β : Type*} {n : ℕ}
    (F : Fin (n+1) → β → ℝ) (v : Fin (n+1) → β) (p : Fin (n+1)) :
    (rankCDFMatrix F v).submatrix p.succAbove p.succAbove =
      rankCDFMatrix (F ∘ p.succAbove) (v ∘ p.succAbove) := by
  ext i j
  simp only [Matrix.submatrix_apply,rankCDFMatrix,Function.comp_apply,Fin.succAbove_lt_succAbove_iff]

/-- If adjacent terminal thresholds agree, subtracting the later column
from the earlier gives the positive pivot in the earlier row. -/
theorem rankCDFMatrix_adjacent_col_sub {β : Type*} {n : ℕ}
    (F : Fin (n+1) → β → ℝ) (v : Fin (n+1) → β) (p : Fin n)
    (hSame : v p.castSucc = v p.succ) :
    (fun i => rankCDFMatrix F v i p.castSucc - rankCDFMatrix F v i p.succ) =
      Pi.single p.castSucc 1 := by
  ext i
  simp only [rankCDFMatrix,hSame]
  by_cases hi : i = p.castSucc
  · subst i
    simp only [lt_self_iff_false,ite_false,sub_zero,Fin.castSucc_lt_succ,ite_true,Pi.single_eq_same]
    ring
  · have hiff : i < p.castSucc ↔ i < p.succ := by
      simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ]
      have hne : i.val ≠ p.val := fun h => hi (Fin.ext h)
      omega
    simp only [hiff,Pi.single_eq_of_ne hi,sub_self]

/-- Repeating the next terminal threshold makes the earlier rank
dispensable. Both its row and column are deleted, with positive sign. -/
theorem rankCDFDet_delete_of_eq_successor {β : Type*} {n : ℕ}
    (F : Fin (n+1) → β → ℝ) (v : Fin (n+1) → β) (p : Fin n)
    (hSame : v p.castSucc = v p.succ) :
    rankCDFDet F v =
      rankCDFDet (F ∘ p.castSucc.succAbove) (v ∘ p.castSucc.succAbove) := by
  let M := rankCDFMatrix F v
  have hne : p.castSucc ≠ p.succ := ne_of_lt (Fin.castSucc_lt_succ (i := p))
  have hcol := Matrix.det_updateCol_add_smul_self M hne (-1 : ℝ)
  have hsub : (fun i => M i p.castSucc + (-1 : ℝ) • M i p.succ) =
      fun i => M i p.castSucc - M i p.succ := by
    funext i
    rw [smul_eq_mul,neg_one_mul,sub_eq_add_neg]
  rw [hsub,rankCDFMatrix_adjacent_col_sub F v p hSame,det_updateCol_diagonal_single,
    rankCDFMatrix_submatrix] at hcol
  exact hcol.symm

/-- A last terminal threshold with full mass in every row omits the last
rank. In particular a true top of the state space gives this operation. -/
theorem rankCDFDet_delete_last_of_mass_one {β : Type*} {n : ℕ}
    (F : Fin (n+1) → β → ℝ) (v : Fin (n+1) → β)
    (hTop : ∀ i, F i (v (Fin.last n)) = 1) :
    rankCDFDet F v =
      rankCDFDet (F ∘ (Fin.last n).succAbove) (v ∘ (Fin.last n).succAbove) := by
  let M := rankCDFMatrix F v
  have hOne : (fun i => M i (Fin.last n)) = Pi.single (Fin.last n) 1 := by
    ext i
    change F i (v (Fin.last n)) - (if i < Fin.last n then 1 else 0) = _
    rw [hTop]
    by_cases hi : i = Fin.last n
    · simp only [hi,lt_self_iff_false,ite_false,sub_zero,Pi.single_eq_same]
    · simp only [lt_of_le_of_ne (Fin.le_last i) hi,ite_true,sub_self,Pi.single_eq_of_ne hi]
  have hUpdate : M.updateCol (Fin.last n) (Pi.single (Fin.last n) 1) = M := by
    rw [← hOne,Matrix.updateCol_eq_self]
  have h := det_updateCol_diagonal_single M (Fin.last n)
  rw [hUpdate,rankCDFMatrix_submatrix] at h
  exact h

end InterlacingDiffusions
