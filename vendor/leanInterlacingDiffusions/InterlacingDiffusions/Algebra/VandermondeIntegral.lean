module

public import InterlacingDiffusions.Basic

/-! Internal algebra for the Brownian interlacing-link normalization. -/

@[expose] public section

namespace InterlacingDiffusions

open Matrix Finset

/-- Consecutive differences of the nonconstant monomial columns retain the
determinant of the Vandermonde matrix. -/
theorem det_consecutivePowers {n : ℕ} (x : Fin (n + 1) → ℝ) :
    (Matrix.of (fun i j : Fin n =>
      x i.succ ^ (j.val + 1) - x i.castSucc ^ (j.val + 1))).det = vandermonde x := by
  let D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Fin.cons (fun j => x 0 ^ j.val)
      (fun i j => x i.succ ^ j.val - x i.castSucc ^ j.val)
  have hdet : (Matrix.vandermonde x).det = D.det := by
    apply Matrix.det_eq_of_forall_row_eq_smul_add_pred (fun _ => 1)
    · intro j
      simp [D]
    · intro i j
      simp [D]
  unfold vandermonde
  rw [hdet, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp [D]
  congr 1

/-- The determinant of the integrated monomial columns has the factorial
normalization of the Vandermonde determinant, with no ordering hypothesis. -/
theorem det_integratedPowers {n : ℕ} (x : Fin (n + 1) → ℝ) :
    (integratedPowers x).det = vandermonde x / (n.factorial : ℝ) := by
  have hprod : (∏ j : Fin n, (j.val + 1 : ℝ)) = (n.factorial : ℝ) := by
    norm_cast
    simpa using Fin.prod_univ_eq_prod_range (fun j : ℕ => j + 1) n
  have hscale :
      (Matrix.of (fun i j : Fin n =>
        x i.succ ^ (j.val + 1) - x i.castSucc ^ (j.val + 1))).det =
        (n.factorial : ℝ) * (integratedPowers x).det := by
    rw [← hprod, ← Matrix.det_mul_row]
    congr 1
    ext i j
    dsimp [integratedPowers, upper, lower]
    have hj : (j.val + 1 : ℝ) ≠ 0 := by positivity
    field_simp
  rw [eq_div_iff (by exact_mod_cast n.factorial_ne_zero), mul_comm,
    ← hscale, det_consecutivePowers]

end InterlacingDiffusions
