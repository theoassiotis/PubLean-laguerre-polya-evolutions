import ISDE.Finite.ScalarGeneratorIntertwining
import Mathlib.LinearAlgebra.Matrix.Block

/-! The augmented determinants and column comparison in the proof of
arXiv:2408.00717v2, §3.2, equations (101)–(104). -/

open scoped BigOperators

namespace ISDE.Finite

/-- The matrix with entries `a` in its first `N` columns and a final column of ones. -/
def augmentedTailMatrix {N : ℕ} (a : Fin (N + 1) → Fin N → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i => Fin.lastCases 1 (a i)

@[simp] theorem augmentedTailMatrix_apply_castSucc {N : ℕ}
    (a : Fin (N + 1) → Fin N → ℝ) (i : Fin (N + 1)) (j : Fin N) :
    augmentedTailMatrix a i j.castSucc = a i j := by
  simp [augmentedTailMatrix]

@[simp] theorem augmentedTailMatrix_apply_last {N : ℕ}
    (a : Fin (N + 1) → Fin N → ℝ) (i : Fin (N + 1)) :
    augmentedTailMatrix a i (Fin.last N) = 1 := by
  simp [augmentedTailMatrix]

/-- An augmented scalar-tail determinant in the proof of the finite intertwining. -/
noncomputable def augmentedTailDeterminant {N : ℕ} (a : Fin (N + 1) → Fin N → ℝ) : ℝ :=
  (augmentedTailMatrix a).det

/-- Subtracting a multiple of the last column from each of the first `N` columns
and then multiplying them by `c` multiplies the determinant by `c ^ N`. -/
theorem augmentedTailDeterminant_affine {N : ℕ} {a b : Fin (N + 1) → Fin N → ℝ}
    (c : ℝ) (d : Fin N → ℝ) (hb : ∀ i j, b i j = c * (a i j - d j)) :
    augmentedTailDeterminant b = c ^ N * augmentedTailDeterminant a := by
  classical
  let T : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := Matrix.of fun i =>
    Fin.lastCases (if i = Fin.last N then 1 else 0)
      (fun j => if i = j.castSucc then c else if i = Fin.last N then -(c * d j) else 0)
  have hT : T.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    have hi : i ≠ Fin.last N := ne_of_lt (lt_of_lt_of_le hij (Fin.le_last j))
    induction j using Fin.lastCases with
    | last => simp [T, hi]
    | cast j => simp [T, hi, ne_of_lt hij]
  have hdiag (i : Fin (N + 1)) : T i i = Fin.lastCases 1 (fun _ => c) i := by
    induction i using Fin.lastCases with
    | last => simp [T]
    | cast i => simp [T]
  have hdet : T.det = c ^ N := by
    rw [Matrix.det_of_isLowerTriangular T hT]
    simp [hdiag, Fin.prod_univ_castSucc]
  have hentries : augmentedTailMatrix b = augmentedTailMatrix a * T := by
    ext i j
    rw [Matrix.mul_apply]
    induction j using Fin.lastCases with
    | last => simp [T]
    | cast j =>
      rw [Fin.sum_univ_castSucc]
      simp [T, hb, Fin.castSucc_ne_last, (Fin.castSucc_ne_last j).symm]
      ring
  rw [augmentedTailDeterminant, augmentedTailDeterminant, hentries, Matrix.det_mul, hdet, mul_comm]

/-- The exponential factors in (101) agree after the column operations in
(104). The two determinants use the same time `t`. -/
theorem weighted_augmentedTailDeterminant_eq (η : ℝ) {N : ℕ} (t : ℝ)
    {a b : Fin (N + 1) → Fin N → ℝ} (d : Fin N → ℝ)
    (hb : ∀ i j, b i j = Real.exp ((η / 2 + (N : ℝ)) * t) * (a i j - d j)) :
    Real.exp (-vandermondeEigenvalue η (N + 1) * t) * augmentedTailDeterminant a =
      Real.exp (-vandermondeEigenvalue η N * t) * augmentedTailDeterminant b := by
  rw [augmentedTailDeterminant_affine _ d hb, ← mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
  have hEigenvalue : -vandermondeEigenvalue η (N + 1) =
      -vandermondeEigenvalue η N + (N : ℝ) * (η / 2 + (N : ℝ)) := by
    have h := vandermondeEigenvalue_succ_sub η N
    linarith
  rw [hEigenvalue, add_mul, mul_assoc]

end ISDE.Finite
