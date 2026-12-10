module
public import CauchyMoments.CauchyEigenvalueEnsemble
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
/-!
# Vandermonde integration on an interlacing box

For increasing endpoints `lam : Fin (n+1) → ℝ`, the integral of the increasing
Vandermonde over `lam i < x i < lam (i+1)` is `Δ(lam) / n!`.

A lower triangular adjacent-difference matrix preserves the augmented
Vandermonde determinant. Its first-column expansion supplies the algebraic
identity needed after integrating each independent row. The analytic proof
expands the actual determinant and applies finite-product Fubini; all
coordinate integrability follows from continuity on finite intervals.

This is an elementary real box-integral identity. No Hermitian spectral
change-of-variables formula is assumed or asserted here.
-/

public section
noncomputable section
open MeasureTheory Set Matrix
namespace CauchyMoments

private def adjacentDifferenceMatrix (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  Matrix.of (Fin.cons (Pi.single 0 1) (fun i => Pi.single i.succ 1 - Pi.single i.castSucc 1))

private theorem adjacentDifferenceMatrix_mul_zero (n : ℕ)
    (M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (j : Fin (n+1)) :
    (adjacentDifferenceMatrix n*M) 0 j = M 0 j := by
  rw [Matrix.mul_apply]
  simp [adjacentDifferenceMatrix, Pi.single_apply]

private theorem adjacentDifferenceMatrix_mul_succ (n : ℕ)
    (M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (i : Fin n) (j : Fin (n+1)) :
    (adjacentDifferenceMatrix n*M) i.succ j = M i.succ j - M i.castSucc j := by
  rw [Matrix.mul_apply]
  simp only [adjacentDifferenceMatrix, Matrix.of_apply, Fin.cons_succ, Pi.sub_apply,
    sub_mul, Finset.sum_sub_distrib]
  simp [Pi.single_apply]

private theorem adjacentDifferenceMatrix_lower (n : ℕ) :
    (adjacentDifferenceMatrix n).IsLowerTriangular := by
  intro i j hij
  change i < j at hij
  cases i using Fin.cases with
  | zero =>
    simp [adjacentDifferenceMatrix, ne_of_gt hij]
  | succ i =>
    simp only [adjacentDifferenceMatrix, Matrix.of_apply, Fin.cons_succ, Pi.sub_apply]
    have hjs : j ≠ i.succ := ne_of_gt hij
    have hjc : j ≠ i.castSucc := by
      intro he
      subst j
      have : ¬i.succ < i.castSucc := by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega
      exact this hij
    simp [hjs, hjc]

private theorem det_adjacentDifferenceMatrix (n : ℕ) :
    (adjacentDifferenceMatrix n).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (adjacentDifferenceMatrix_lower n)]
  apply Finset.prod_eq_one
  intro i hi
  cases i using Fin.cases with
  | zero => simp [adjacentDifferenceMatrix]
  | succ i =>
    have hne : i.succ ≠ i.castSucc := by exact Fin.ne_of_val_ne (by simp)
    simp [adjacentDifferenceMatrix, Pi.single_eq_of_ne hne]

/-- Adjacent differences of the nonconstant Vandermonde columns retain the
full augmented Vandermonde determinant. This is a polynomial identity for
all endpoint tuples. -/
theorem det_adjacent_power_differences (n : ℕ) (lam : Fin (n+1) → ℝ) :
    (Matrix.of (fun i j : Fin n => lam i.succ^(j.val+1)-lam i.castSucc^(j.val+1))).det =
      eigenvalueVandermonde lam := by
  let M := adjacentDifferenceMatrix n * Matrix.vandermonde lam
  have hMdet : M.det = eigenvalueVandermonde lam := by
    rw [Matrix.det_mul, det_adjacentDifferenceMatrix, one_mul, Matrix.det_vandermonde]
    rfl
  have hcol : ∀ i : Fin n, M i.succ 0 = 0 := by
    intro i
    dsimp only [M]
    rw [adjacentDifferenceMatrix_mul_succ]
    simp
  have hfirst : M 0 0 = 1 := by
    dsimp only [M]
    rw [adjacentDifferenceMatrix_mul_zero]
    simp
  have hminor : M.submatrix Fin.succ Fin.succ =
      Matrix.of (fun i j : Fin n => lam i.succ^(j.val+1)-lam i.castSucc^(j.val+1)) := by
    ext i j
    exact adjacentDifferenceMatrix_mul_succ n _ i j.succ
  have hexp := Matrix.det_succ_column_zero M
  rw [Fin.sum_univ_succ, hfirst] at hexp
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero] at hexp
  have hsum : (∑ i : Fin n, (-1:ℝ)^(i.succ.val)*M i.succ 0*
      (M.submatrix i.succ.succAbove Fin.succ).det) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [hcol, mul_zero, zero_mul]
  rw [hsum, add_zero, hminor] at hexp
  exact hexp.symm.trans hMdet

private theorem det_row_expansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) :
    M.det = ∑ σ : Equiv.Perm ι, (((Equiv.Perm.sign σ:ℤ):ℝ))*∏ i, M i (σ i) := by
  rw [←Matrix.det_transpose, Matrix.det_apply']
  rfl

/-- Fubini for a determinant whose rows depend on independent coordinates. -/
theorem integral_determinant_independent_rows {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → Measure ℝ) [∀ i, SigmaFinite (μ i)] (f : ι → ι → ℝ → ℝ)
    (hf : ∀ i j, Integrable (f i j) (μ i)) :
    (∫ x : ι → ℝ, (Matrix.of (fun i j => f i j (x i))).det ∂Measure.pi μ) =
      (Matrix.of (fun i j => ∫ t : ℝ, f i j t ∂μ i)).det := by
  simp only [det_row_expansion, Matrix.of_apply]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, integral_fintype_prod_eq_prod]
  · intro σ hσ
    exact (Integrable.fintype_prod (fun i => hf i (σ i))).const_mul _

theorem integrable_determinant_independent_rows {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → Measure ℝ) [∀ i, SigmaFinite (μ i)] (f : ι → ι → ℝ → ℝ)
    (hf : ∀ i j, Integrable (f i j) (μ i)) :
    Integrable (fun x : ι → ℝ => (Matrix.of (fun i j => f i j (x i))).det) (Measure.pi μ) := by
  simp only [det_row_expansion, Matrix.of_apply]
  apply integrable_finsetSum
  intro σ hσ
  exact (Integrable.fintype_prod (fun i => hf i (σ i))).const_mul _

private theorem integral_Ioo_pow (a b : ℝ) (hab : a ≤ b) (j : ℕ) :
    (∫ t : ℝ in Ioo a b, t^j) = (b^(j+1)-a^(j+1))/(j+1) := by
  rw [MeasureTheory.restrict_Ioo_eq_restrict_Ioc,
    ←intervalIntegral.integral_of_le hab, integral_pow]

private theorem integrableOn_Ioo_pow (a b : ℝ) (hab : a ≤ b) (j : ℕ) :
    IntegrableOn (fun t : ℝ => t^j) (Ioo a b) := by
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp
    ((continuous_id.pow j).intervalIntegrable a b)

/-- The open box of interlacing intermediate eigenvalues. -/
@[expose] def interlacingBox {n : ℕ} (lam : Fin (n+1) → ℝ) : Set (Fin n → ℝ) :=
  Set.univ.pi (fun i : Fin n => Ioo (lam i.castSucc) (lam i.succ))

@[simp] theorem mem_interlacingBox {n : ℕ} (lam : Fin (n+1) → ℝ) (x : Fin n → ℝ) :
    x ∈ interlacingBox lam ↔ ∀ i : Fin n, lam i.castSucc < x i ∧ x i < lam i.succ := by
  simp [interlacingBox]

theorem measurableSet_interlacingBox {n : ℕ} (lam : Fin (n+1) → ℝ) :
    MeasurableSet (interlacingBox lam) := by
  exact MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)

theorem det_integrated_adjacent_powers (n : ℕ) (lam : Fin (n+1) → ℝ) :
    (Matrix.of (fun i j : Fin n =>
      (lam i.succ^(j.val+1)-lam i.castSucc^(j.val+1))/((j.val+1:ℕ):ℝ))).det =
      eigenvalueVandermonde lam/(n.factorial:ℝ) := by
  have he : Matrix.of (fun i j : Fin n =>
      (lam i.succ^(j.val+1)-lam i.castSucc^(j.val+1))/((j.val+1:ℕ):ℝ)) =
      Matrix.of (fun i j : Fin n => (((j.val+1:ℕ):ℝ))⁻¹*
        (lam i.succ^(j.val+1)-lam i.castSucc^(j.val+1))) := by
    ext i j
    simp only [Matrix.of_apply, div_eq_mul_inv]
    ring
  have hdet := Matrix.det_mul_row (fun j : Fin n => (((j.val+1:ℕ):ℝ))⁻¹)
    (Matrix.of (fun i j : Fin n => lam i.succ^(j.val+1)-lam i.castSucc^(j.val+1)))
  simp only [Matrix.of_apply] at hdet
  rw [he, hdet, det_adjacent_power_differences]
  have hp : (∏ j : Fin n, (((j.val+1:ℕ):ℝ))⁻¹) = (n.factorial:ℝ)⁻¹ := by
    rw [Finset.prod_inv_distrib]
    congr 1
    rw [Fin.prod_univ_eq_prod_range (fun j : ℕ => ((j+1:ℕ):ℝ)) n]
    norm_cast
    exact Finset.prod_range_add_one_eq_factorial n
  rw [hp]
  ring

/-- The Vandermonde is integrable on each finite interlacing box. -/
theorem integrableOn_interlacingBox_vandermonde (n : ℕ) (lam : Fin (n+1) → ℝ)
    (hlam : StrictMono lam) :
    IntegrableOn (fun x : Fin n → ℝ => eigenvalueVandermonde x) (interlacingBox lam) := by
  have hle (i : Fin n) : lam i.castSucc ≤ lam i.succ :=
    (hlam (by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega)).le
  have hΔ (x : Fin n → ℝ) : eigenvalueVandermonde x = (Matrix.vandermonde x).det := by
    rw [Matrix.det_vandermonde]
    rfl
  simp_rw [hΔ]
  rw [IntegrableOn, interlacingBox, MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  change Integrable (fun x : Fin n → ℝ => (Matrix.of (fun i j : Fin n => x i^j.val)).det)
    (Measure.pi (fun i : Fin n => volume.restrict (Ioo (lam i.castSucc) (lam i.succ))))
  apply integrable_determinant_independent_rows
    (fun i : Fin n => volume.restrict (Ioo (lam i.castSucc) (lam i.succ)))
    (fun (_i : Fin n) (j : Fin n) (t : ℝ) => t^j.val)
  intro i j
  exact integrableOn_Ioo_pow _ _ (hle i) j.val

/-- The actual Lebesgue integral over the interlacing box. All coordinate
integrability follows internally from polynomial continuity on finite
intervals. No spectral-change-of-variables premise is used. -/
theorem integral_interlacingBox_vandermonde (n : ℕ) (lam : Fin (n+1) → ℝ)
    (hlam : StrictMono lam) :
    (∫ x : Fin n → ℝ in interlacingBox lam, eigenvalueVandermonde x) =
      eigenvalueVandermonde lam/(n.factorial:ℝ) := by
  have hle (i : Fin n) : lam i.castSucc ≤ lam i.succ :=
    (hlam (by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega)).le
  have hΔ (x : Fin n → ℝ) : eigenvalueVandermonde x = (Matrix.vandermonde x).det := by
    rw [Matrix.det_vandermonde]
    rfl
  simp_rw [hΔ]
  rw [interlacingBox, MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  change (∫ x : Fin n → ℝ, (Matrix.of (fun i j : Fin n => x i^j.val)).det
    ∂Measure.pi (fun i : Fin n => volume.restrict (Ioo (lam i.castSucc) (lam i.succ)))) = _
  rw [integral_determinant_independent_rows
    (fun i : Fin n => volume.restrict (Ioo (lam i.castSucc) (lam i.succ)))
    (fun (_i : Fin n) (j : Fin n) (t : ℝ) => t^j.val)]
  · simp_rw [integral_Ioo_pow _ _ (hle _)]
    simpa only [Nat.cast_add, Nat.cast_one] using det_integrated_adjacent_powers n lam
  · intro i j
    exact integrableOn_Ioo_pow _ _ (hle i) j.val

theorem strictMono_of_mem_interlacingBox {n : ℕ} (lam : Fin (n+1) → ℝ)
    (hlam : StrictMono lam) {x : Fin n → ℝ} (hx : x ∈ interlacingBox lam) :
    StrictMono x := by
  rw [mem_interlacingBox] at hx
  intro i j hij
  have hle : i.succ ≤ j.castSucc := by
    change i.val+1 ≤ j.val
    have : i.val < j.val := hij
    omega
  exact lt_trans (hx i).2 (lt_of_le_of_lt (hlam.monotone hle) (hx j).1)

theorem eigenvalueVandermonde_pos_of_strictMono {n : ℕ} (x : Fin n → ℝ)
    (hx : StrictMono x) : 0 < eigenvalueVandermonde x := by
  unfold eigenvalueVandermonde
  apply Finset.prod_pos
  intro i hi
  apply Finset.prod_pos
  intro j hj
  exact sub_pos.mpr (hx (Finset.mem_Ioi.mp hj))

theorem integral_interlacingBox_abs_vandermonde (n : ℕ) (lam : Fin (n+1) → ℝ)
    (hlam : StrictMono lam) :
    (∫ x : Fin n → ℝ in interlacingBox lam, |eigenvalueVandermonde x|) =
      eigenvalueVandermonde lam/(n.factorial:ℝ) := by
  rw [←integral_interlacingBox_vandermonde n lam hlam]
  apply setIntegral_congr_fun (measurableSet_interlacingBox lam)
  intro x hx
  exact abs_of_pos (eigenvalueVandermonde_pos_of_strictMono x
    (strictMono_of_mem_interlacingBox lam hlam hx))

end CauchyMoments
end
