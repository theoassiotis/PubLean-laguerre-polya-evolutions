module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Fin.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Exact adjacent-collision recursion of the Proposition 2.5 CDF determinant
(arXiv:1607.07182v3, tagged source lines695–716). This is algebra only; no
coalescing process, determinant positivity or transition law is assumed. -/

@[expose] public section
noncomputable section
open Set Matrix
open scoped BigOperators
namespace InterlacingDiffusions

/-- The literal matrix in Proposition2.5, with its strict indicator. -/
def coalescingCDFMatrix {n : ℕ} (F : ℝ → ℝ → ℝ) (z z' : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => F (z i) (z' j) - if i < j then 1 else 0

def coalescingCDFDet {n : ℕ} (F : ℝ → ℝ → ℝ) (z z' : Fin n → ℝ) : ℝ :=
  (coalescingCDFMatrix F z z').det

/-- Diagonal unit pivot: removing the same row and column has positive sign. -/
lemma det_updateRow_diagonal_single {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (p : Fin (n+1)) :
    (M.updateRow p (Pi.single p 1)).det = (M.submatrix p.succAbove p.succAbove).det := by
  rw [Matrix.det_succ_row _ p,Finset.sum_eq_single p]
  · have hsign : (-1 : ℝ)^((p : ℕ)+(p : ℕ)) = 1 := by
      rw [pow_add]
      rw [← mul_pow]
      norm_num
    simp only [Matrix.updateRow_self,Pi.single_eq_same,hsign,one_mul,mul_one]
    congr 1
    ext i j
    simp only [Matrix.submatrix_apply,Matrix.updateRow_apply,Fin.succAbove_ne,ite_false]
  · intro j _ hj
    simp only [Matrix.updateRow_self,Pi.single_eq_of_ne hj, mul_zero,zero_mul]
  · simp

/-- At an adjacent collision, subtracting the previous row gives precisely
one positive unit pivot in the later coordinate's column. -/
lemma coalescingCDFMatrix_adjacent_row_sub {n : ℕ} (F : ℝ → ℝ → ℝ)
    (z z' : Fin (n+1) → ℝ) (i : Fin n) (hcollision : z i.castSucc = z i.succ) :
    coalescingCDFMatrix F z z' i.succ - coalescingCDFMatrix F z z' i.castSucc = Pi.single i.succ 1 := by
  ext j
  simp only [Pi.sub_apply,coalescingCDFMatrix]
  rw [← hcollision]
  by_cases hj : j = i.succ
  · subst j
    simp only [lt_self_iff_false,ite_false,sub_zero,Fin.castSucc_lt_succ,ite_true,Pi.single_eq_same]
    ring
  · have hiff : i.castSucc < j ↔ i.succ < j := by
      simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ]
      have hne : j.val ≠ i.val+1 := fun h => hj (Fin.ext h)
      omega
    simp only [hiff,Pi.single_eq_of_ne hj]
    ring

/-- Deleting a common row/column preserves the literal strict indicator. -/
lemma coalescingCDFMatrix_submatrix {n : ℕ} (F : ℝ → ℝ → ℝ)
    (z z' : Fin (n+1) → ℝ) (p : Fin (n+1)) :
    (coalescingCDFMatrix F z z').submatrix p.succAbove p.succAbove =
      coalescingCDFMatrix F (z ∘ p.succAbove) (z' ∘ p.succAbove) := by
  ext i j
  simp only [Matrix.submatrix_apply,coalescingCDFMatrix,Function.comp_apply,Fin.succAbove_lt_succAbove_iff]

/-- Exact adjacent source-collision recursion. The later source coordinate and
later terminal threshold are both deleted, with no sign or scalar factor. -/
theorem coalescingCDFDet_adjacent_collision {n : ℕ} (F : ℝ → ℝ → ℝ)
    (z z' : Fin (n+1) → ℝ) (i : Fin n) (hcollision : z i.castSucc = z i.succ) :
    coalescingCDFDet F z z' =
      coalescingCDFDet F (z ∘ i.succ.succAbove) (z' ∘ i.succ.succAbove) := by
  let M := coalescingCDFMatrix F z z'
  have hne : i.succ ≠ i.castSucc := ne_of_gt (Fin.castSucc_lt_succ (i := i))
  have hrow := Matrix.det_updateRow_add_smul_self M hne (-1 : ℝ)
  have hsub : M i.succ + (-1 : ℝ) • M i.castSucc = M i.succ - M i.castSucc := by
    ext j
    simp only [Pi.add_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul,neg_one_mul,sub_eq_add_neg]
  rw [hsub,coalescingCDFMatrix_adjacent_row_sub F z z' i hcollision,det_updateRow_diagonal_single,
    coalescingCDFMatrix_submatrix] at hrow
  exact hrow.symm

end InterlacingDiffusions
