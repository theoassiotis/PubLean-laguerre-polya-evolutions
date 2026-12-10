import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The adjacent-column and adjacent-row operations in the proof of
Olshanski's Theorem 3.3, arXiv:1302.7116v1, following (22). -/

open Matrix MeasureTheory Set
open scoped BigOperators

namespace ISDE.Approximation

private def predecessorMatrix (k : ℕ) : Matrix (Fin (k+1)) (Fin (k+1)) ℝ :=
  Matrix.of fun i j => if i.val = j.val + 1 then 1 else 0

private def differenceMatrix (k : ℕ) : Matrix (Fin (k+1)) (Fin (k+1)) ℝ :=
  1 - predecessorMatrix k

private theorem det_differenceMatrix (k : ℕ) : (differenceMatrix k).det = 1 := by
  have hlower : (differenceMatrix k).IsLowerTriangular := by
    intro i j hij
    have hv : i.val < j.val := hij
    have hn : i.val ≠ j.val+1 := by omega
    have hne : i ≠ j := fun h => (ne_of_lt hv) (congrArg Fin.val h)
    simp [differenceMatrix, predecessorMatrix, Matrix.one_apply_ne hne, hn]
  rw [Matrix.det_of_isLowerTriangular _ hlower]
  exact Finset.prod_eq_one fun i _ => by simp [differenceMatrix, predecessorMatrix]

private theorem differenceMatrix_mul_zero {k : ℕ} (A : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)
    (j : Fin (k+1)) : (differenceMatrix k * A) 0 j = A 0 j := by
  rw [differenceMatrix, Matrix.sub_mul, Matrix.one_mul]
  simp [predecessorMatrix, Matrix.mul_apply]

private theorem differenceMatrix_mul_succ {k : ℕ} (A : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)
    (i : Fin k) (j : Fin (k+1)) : (differenceMatrix k * A) i.succ j =
      A i.succ j - A i.castSucc j := by
  have h (l : Fin (k+1)) : i.val = l.val ↔ l = i.castSucc := by
    rw [Fin.ext_iff]
    exact eq_comm
  rw [differenceMatrix, Matrix.sub_mul, Matrix.one_mul]
  simp [predecessorMatrix, Matrix.mul_apply, h, ite_mul]

private theorem mul_differenceMatrix_castSucc {k : ℕ} (A : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)
    (i : Fin (k+1)) (j : Fin k) : (A * differenceMatrix k) i j.castSucc =
      A i j.castSucc - A i j.succ := by
  have h (l : Fin (k+1)) : l.val = j.val+1 ↔ l = j.succ := by
    rw [Fin.ext_iff]
    rfl
  rw [differenceMatrix, Matrix.mul_sub, Matrix.mul_one]
  simp [predecessorMatrix, Matrix.mul_apply, h, mul_ite]

private theorem mul_differenceMatrix_last {k : ℕ} (A : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)
    (i : Fin (k+1)) : (A * differenceMatrix k) i (Fin.last k) = A i (Fin.last k) := by
  have h (l : Fin (k+1)) : l.val ≠ k+1 := ne_of_lt l.isLt
  rw [differenceMatrix, Matrix.mul_sub, Matrix.mul_one]
  simp [predecessorMatrix, Matrix.mul_apply, h]

/-- Passing from interval columns to their cumulative tails, then taking
adjacent row differences after the constant first column, preserves the
determinant. The formulas use the matching row and column indices. -/
theorem det_windowIntervals_eq_adjacentTails {k : ℕ}
    (F G : Matrix (Fin (k+1)) (Fin (k+1)) ℝ)
    (hfirst : ∀ i, G i 0 = 1)
    (hinterval : ∀ i (j : Fin k), F i j.castSucc = G i j.castSucc - G i j.succ)
    (hlast : ∀ i, F i (Fin.last k) = G i (Fin.last k)) :
    F.det = (Matrix.of (fun (i j : Fin k) => G i.succ j.succ - G i.castSucc j.succ)).det := by
  have hFG : F = G * differenceMatrix k := by
    ext i j
    refine Fin.lastCases ?_ (fun l => ?_) j
    · rw [mul_differenceMatrix_last, hlast]
    · rw [mul_differenceMatrix_castSucc, hinterval]
  rw [hFG, Matrix.det_mul, det_differenceMatrix, mul_one]
  calc
    G.det = (differenceMatrix k * G).det := by
      rw [Matrix.det_mul, det_differenceMatrix, one_mul]
    _ = _ := by
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      simp only [differenceMatrix_mul_zero, differenceMatrix_mul_succ, hfirst, sub_self,
        mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero, one_mul,
        Fin.succAbove_zero]
      congr 1
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.of_apply, differenceMatrix_mul_succ]

/-- Integrating the window determinant over the product of its column
intervals integrates each entry in its own column. -/
theorem integral_windowDeterminant_pi {k : ℕ} (f : Fin k → ℝ → ℝ) (I : Fin k → Set ℝ)
    (hf : ∀ i j, IntegrableOn (f i) (I j)) :
    (∫ x : Fin k → ℝ in (Set.univ : Set (Fin k)).pi I,
      (Matrix.of (fun i j => f i (x j))).det ∂Measure.pi (fun _ => volume)) =
      (Matrix.of (fun i j => ∫ t in I j, f i t)).det := by
  rw [Measure.restrict_pi_pi]
  simp only [Matrix.det_apply', Matrix.of_apply]
  have hσ (σ : Equiv.Perm (Fin k)) (i : Fin k) :
      Integrable (f (σ i)) (volume.restrict (I i)) := hf (σ i) i
  rw [integral_finsetSum _ (fun σ _ => (Integrable.fintype_prod (hσ σ)).const_mul _)]
  apply Finset.sum_congr rfl
  intro σ _
  rw [integral_const_mul, integral_fintype_prod_eq_prod]

end ISDE.Approximation
